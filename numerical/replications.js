// Independent numerical checks for fixed Nexus results. No server or third-party code.
// All reference rows are computed from the stated inputs in IEEE 754 double precision.
// The columns headed "Paper" contain transcribed comparison values only.
const { abs, exp, log2, max, min, sqrt } = Math;

function requireValue( test, message ) {
    if ( !test ) throw new Error( message );
}

function matrix( n ) {
    return Array.from( { length: n }, () => new Float64Array( n ) );
}

// Cholesky solve for a symmetric positive definite matrix, with a residual check
// against the unchanged matrix on the actual right hand side.
function solve( a, b ) {
    const n = b.length;
    const l = matrix( n );
    const v = Float64Array.from( b );
    for ( let i = 0; i < n; ++i ) {
        for ( let j = 0; j <= i; ++j ) {
            let x = a[ i ][ j ];
            for ( let k = 0; k < j; ++k ) x -= l[ i ][ k ] * l[ j ][ k ];
            if ( i === j ) {
                requireValue( x > 0, 'Nonpositive pivot' );
                l[ i ][ i ] = sqrt( x );
            } else {
                l[ i ][ j ] = x / l[ j ][ j ];
                v[ i ] -= l[ i ][ j ] * v[ j ];
            }
        }
        v[ i ] /= l[ i ][ i ];
    }
    for ( let i = n - 1; i >= 0; --i ) {
        for ( let j = i + 1; j < n; ++j ) v[ i ] -= l[ j ][ i ] * v[ j ];
        v[ i ] /= l[ i ][ i ];
    }
    for ( let i = 0; i < n; ++i ) {
        let residual = -b[ i ];
        for ( let j = 0; j < n; ++j ) residual += a[ i ][ j ] * v[ j ];
        requireValue( abs( residual ) < 2e-10 * ( 1 + abs( b[ i ] ) ), 'Solve residual' );
    }
    return v;
}

// Householder tridiagonalization and a Sturm count. The original problem
// has positive eigenvalues. The maximum absolute row sum is an upper bound.
function conditionNumber( a ) {
    const n = a.length;
    const bound = max( ...a.map( ( row ) => row.reduce( ( s, v ) => s + abs( v ), 0 ) ) );
    const u = new Float64Array( n );
    const v = new Float64Array( n );
    const squared = new Float64Array( n );
    for ( let k = 0; k < n - 1; ++k ) {
        let len2 = 0;
        for ( let i = k + 1; i < n; ++i ) {
            u[ i ] = a[ i ][ k ];
            len2 += u[ i ] ** 2;
        }
        squared[ k + 1 ] = len2;
        if ( len2 === 0 ) continue;
        const shift = u[ k + 1 ] < 0 ? -sqrt( len2 ) : sqrt( len2 );
        const norm = sqrt( 2 * ( len2 + u[ k + 1 ] * shift ) );
        u[ k + 1 ] += shift;
        for ( let i = k + 1; i < n; ++i ) u[ i ] /= norm;
        let dot = 0;
        for ( let i = k + 1; i < n; ++i ) {
            let sum = 0;
            for ( let j = k + 1; j < n; ++j ) sum += a[ i ][ j ] * u[ j ];
            v[ i ] = sum;
            dot += sum * u[ i ];
        }
        for ( let i = k + 1; i < n; ++i ) v[ i ] = 2 * ( v[ i ] - dot * u[ i ] );
        for ( let i = k + 1; i < n; ++i )
            for ( let j = k + 1; j < n; ++j ) a[ i ][ j ] -= u[ i ] * v[ j ] + v[ i ] * u[ j ];
    }
    function eigen( rank ) {
        let lo = 0,
            hi = bound;
        for ( let k = 0; k < 55; ++k ) {
            const x = ( lo + hi ) / 2;
            let count = 0,
                pivot = 1;
            for ( let i = 0; i < n; ++i ) {
                pivot = a[ i ][ i ] - x - squared[ i ] / pivot;
                if ( abs( pivot ) < 1e-150 ) pivot = -1e-150;
                if ( pivot < 0 ) ++count;
            }
            if ( count < rank ) lo = x;
            else hi = x;
        }
        return ( lo + hi ) / 2;
    }
    return eigen( n ) / eigen( 1 );
}

const r3 = sqrt( 3 / 5 );
const gauss = [
    [ ( 1 - r3 ) / 2, 5 / 18 ],
    [ 0.5, 4 / 9 ],
    [ ( 1 + r3 ) / 2, 5 / 18 ],
];
const delta = 0.4;

// N7, (5.1)–(5.4). We use linear elements in the open interval. The two
// one-sided endpoint degrees of freedom are free. All exterior values vanish.
function mesh( m, seed, pin ) {
    const n = ( 5 * m ) / 2;
    const grid = [ 0 ];
    let state = seed;
    for ( let i = 1; i < n; ++i ) {
        state = ( Math.imul( state, 1664525 ) + 1013904223 ) >>> 0;
        const fixed = pin && ( i === m || i === n - m );
        const offset = !seed || fixed ? 0 : 0.2 * ( state / 4294967296 - 0.5 );
        grid.push( ( i + offset ) / n );
    }
    return [ ...grid, 1 ];
}

// Integrate a kernel times the two y-hats on [left,right]. Both factors
// are affine here, including on each side of the triangular peak.
function addPair( grid, a, i, j, x, left, right, wl, wr, triangle ) {
    const width = grid[ j + 1 ] - grid[ j ];
    const p = ( left - grid[ j ] ) / width;
    const q = ( right - grid[ j ] ) / width;
    const kl = triangle ? ( 1 - abs( left - x ) / delta ) / delta : 0.5 / delta;
    const kr = triangle ? ( 1 - abs( right - x ) / delta ) / delta : 0.5 / delta;
    const yr = ( ( right - left ) * ( ( 2 * p + q ) * kl + ( p + 2 * q ) * kr ) ) / 6;
    const yl = ( ( right - left ) * ( kl + kr ) ) / 2 - yr;
    a[ i ][ j ] -= wl * yl;
    a[ i ][ j + 1 ] -= wl * yr;
    a[ i + 1 ][ j ] -= wr * yl;
    a[ i + 1 ][ j + 1 ] -= wr * yr;
}

function discreteSolution( example, m, seed = 0, pin = false ) {
    const grid = mesh( m, seed, pin );
    const n = grid.length;
    const a = matrix( n );
    const b = new Float64Array( n );
    const triangle = example === 3;
    for ( let i = 0; i + 1 < n; ++i ) {
        const left = grid[ i ],
            right = grid[ i + 1 ],
            h = right - left;
        a[ i ][ i ] += h / 3;
        a[ i + 1 ][ i + 1 ] += h / 3;
        a[ i ][ i + 1 ] += h / 6;
        a[ i + 1 ][ i ] += h / 6;
        // Split at each translated knot so the outer integration for the
        // matrix is exact on nonuniform grids as well.
        const cuts = [ left, right ];
        for ( const y of grid )
            for ( const x of [ y - delta, y + delta ] )
                if ( left + 1e-14 < x && x < right - 1e-14 ) cuts.push( x );
        cuts.sort( ( x, y ) => x - y );
        for ( let p = 1; p < cuts.length; ++p ) {
            const width = cuts[ p ] - cuts[ p - 1 ];
            for ( const [ point, weight ] of gauss ) {
                const x = cuts[ p - 1 ] + point * width;
                const low = max( 0, x - delta ),
                    high = min( 1, x + delta );
                const wr = ( weight * width * ( x - left ) ) / h;
                const wl = weight * width - wr;
                const f = triangle
                    ? 0.01 * exp( 6 * x )
                    : example === 2
                      ? exp( x )
                      : x * x - ( high ** 3 - low ** 3 ) / ( 6 * delta );
                b[ i ] += wl * f;
                b[ i + 1 ] += wr * f;
                for ( let j = 0; j + 1 < n && grid[ j ] < high; ++j ) {
                    const lo = max( low, grid[ j ] ),
                        hi = min( high, grid[ j + 1 ] );
                    if ( hi <= lo ) continue;
                    if ( triangle && lo < x && x < hi ) {
                        addPair( grid, a, i, j, x, lo, x, wl, wr, true );
                        addPair( grid, a, i, j, x, x, hi, wl, wr, true );
                    } else addPair( grid, a, i, j, x, lo, hi, wl, wr, triangle );
                }
            }
        }
    }
    for ( let i = 0; i < n; ++i )
        for ( let j = 0; j < i; ++j )
            requireValue( abs( a[ i ][ j ] - a[ j ][ i ] ) < 1e-12, 'Galerkin symmetry' );
    const values = solve( a, b );
    return { grid, values, condition: example === 1 ? conditionNumber( a ) : null };
}

function gridError( solution, finer ) {
    const { grid, values } = solution;
    const cuts = finer ? [ ...new Set( grid.concat( finer.grid ) ) ].sort( ( a, b ) => a - b ) : grid;
    let error = 0,
        derivative = 0,
        i = 0,
        j = 0;
    for ( let k = 1; k < cuts.length; ++k ) {
        const a = cuts[ k - 1 ],
            h = cuts[ k ] - a;
        while ( grid[ i + 1 ] <= a ) ++i;
        const slope = ( values[ i + 1 ] - values[ i ] ) / ( grid[ i + 1 ] - grid[ i ] );
        let refSlope = 0;
        if ( finer ) {
            while ( finer.grid[ j + 1 ] <= a ) ++j;
            refSlope =
                ( finer.values[ j + 1 ] - finer.values[ j ] ) / ( finer.grid[ j + 1 ] - finer.grid[ j ] );
        }
        for ( const [ t, w ] of gauss ) {
            const x = a + h * t;
            const target = finer ? finer.values[ j ] + refSlope * ( x - finer.grid[ j ] ) : x * x;
            const diff = values[ i ] + slope * ( x - grid[ i ] ) - target;
            error += h * w * diff ** 2;
            derivative += h * w * ( slope - ( finer ? refSlope : 2 * x ) ) ** 2;
        }
    }
    return [ sqrt( error ), sqrt( derivative ) ];
}

// Each check has one recorded run. The second setting is an exploration,
// which does not change either the saved evidence or its verification scope.
function printed( value, reference, digits = 3 ) {
    return Number( value.toPrecision( digits ) ) === reference;
}

function tableOne( alternate ) {
    const cells = [ 4, 8, 16, 32, 64, 128 ];
    const paper = [
        [ 7.45e-4, 5.77e-2, 5.8875 ],
        [ 1.86e-4, 2.89e-2, 6.7743 ],
        [ 4.66e-5, 1.44e-2, 6.9926 ],
        [ 1.16e-5, 7.22e-3, 7.0294 ],
        [ 2.91e-6, 3.61e-3, 7.0282 ],
        [ 7.28e-7, 1.8e-3, 7.0225 ],
    ];
    const rows = cells.map( ( m, i ) => {
        const solution = discreteSolution( 1, m, alternate ? 2017 : 0 );
        const [ l2, grad ] = gridError( solution );
        const [ l, g, c ] = paper[ i ];
        if ( !alternate ) {
            requireValue(
                printed( l2, l ) && printed( grad, g ) && Number( solution.condition.toFixed( 4 ) ) === c,
                'Table 1 discrepancy at ' + m,
            );
        }
        return [ m, l2, l, grad, g, solution.condition, c ];
    } );
    return {
        inputs: alternate
            ? 'Jitter ≤ 0.1h · seed 2017 · δ = 0.4'
            : 'Uniform P1 · δ = 0.4 · u(x) = x²',
        headline: alternate
            ? 'Perturbed grid compared with the uniform table'
            : '18 of 18 entries match at the printed precision',
        method: 'Both endpoint values are free on the interior side. The exterior is zero. Integrate the constant kernel against linear hats, solve by Cholesky and compare with x². Reduce the symmetric matrix to tridiagonal form to bracket its extreme eigenvalues.',
        columns: [
            'δ/h',
            'L² error',
            'Paper L²',
            'Derivative',
            'Paper derivative',
            'Condition',
            'Paper cond.',
        ],
        rows,
        plot: {
            x: 'δ/h',
            y: 'Error',
            labels: [ 'L²', 'Derivative' ],
            logX: true,
            logY: true,
            points: rows.map( ( r ) => [ r[ 0 ], r[ 1 ], r[ 3 ] ] ),
        },
    };
}

function meshComparison( example, alternate ) {
    const seed = alternate ? 2021 : 2017;
    const pins = example === 2;
    const reference = pins
        ? [ 6.98e-3, 1.72e-3, 4.1e-4, 1.01e-4, 2.49e-5 ]
        : [ 1.18e-2, 2.74e-3, 6.61e-4, 1.62e-4, 4.03e-5 ];
    const perturbed = pins
        ? [ 9.34e-3, 3.41e-3, 1.24e-3, 4.26e-4, 1.59e-4 ]
        : [ 1.11e-2, 2.61e-3, 6.08e-4, 1.51e-4, 3.76e-5 ];
    const levels = [ 4, 8, 16, 32, 64, 128 ];
    const first = levels.map( ( m ) => discreteSolution( example, m, pins ? seed : 0, pins ) );
    const second = levels.map( ( m ) => discreteSolution( example, m, seed ) );
    const rows = levels.slice( 0, -1 ).map( ( m, i ) => {
        const [ x, dx ] = gridError( first[ i ], first[ i + 1 ] );
        const [ y, dy ] = gridError( second[ i ], second[ i + 1 ] );
        if ( !pins ) {
            const derivative = [ 0.72, 0.36, 0.179, 0.089, 0.0444 ];
            requireValue(
                printed( x, reference[ i ] ) && printed( dx, derivative[ i ] ),
                'Uniform mesh discrepancy',
            );
        }
        return [ m, x, reference[ i ], y, perturbed[ i ], dx, dy ];
    } );
    const order = ( index ) => log2( rows[ 0 ][ index ] / rows[ 4 ][ index ] ) / 4;
    const p = order( 1 ),
        q = order( 3 );
    requireValue(
        abs( p - 2 ) < 0.2 && ( pins ? p > q && rows[ 4 ][ 1 ] < rows[ 4 ][ 3 ] : abs( q - 2 ) < 0.2 ),
        'Refinement trend',
    );
    const base = pins ? 'Pinned' : 'Uniform';
    return {
        inputs:
            'δ = 0.4 · jitter ≤ 0.1h · seed ' +
            seed +
            ( pins ? ' · b(x) = exp(x)' : ' · b(x) = 0.01 exp(6x)' ),
        headline:
            'L² orders over four refinements · ' +
            base.toLowerCase() +
            ' ' +
            p.toFixed( 3 ) +
            ' · perturbed ' +
            q.toFixed( 3 ),
        method:
            ( pins
                ? 'Compare the same random offsets with and without pinning the two nodes at 0.4 and 0.6. '
                : 'The tent kernel vanishes at the horizon. The uniform-grid L² and derivative errors agree with all ten printed values in Table 6. ' ) +
            'Compute differences between consecutive levels h and h/2 by integrating over their merged knots. The paper does not specify its random draws.',
        columns: [
            'δ/h',
            base + ' L²',
            'Paper L²',
            'Jittered L²',
            'Paper jittered',
            base + ' derivative',
            'Jittered derivative',
        ],
        rows,
        plot: {
            x: 'δ/h',
            y: 'L² error',
            labels: [ base, 'Perturbed' ],
            logX: true,
            logY: true,
            points: rows.map( ( r ) => [ r[ 0 ], r[ 1 ], r[ 3 ] ] ),
        },
    };
}

// Tao, Tian and Du, §5.4, Figure 1. The first-cell value fixes the
// Neumann constant. It is inferred from the drawing. A second run
// matches the mean of the target polynomial instead.
function fixedRatio( alternate ) {
    const levels = [ 16, 32, 1024 ];
    const target = ( x ) => x ** 2 * ( 1 - x ) ** 2;
    const slope = ( x ) => 2 * x * ( 1 - x ) * ( 1 - 2 * x );
    const profiles = [];
    const rows = levels.map( ( n ) => {
        const h = 1 / n,
            stiffness = 3 / ( 2 * h );
        const load = Array.from( { length: n }, ( _, i ) => slope( i * h ) - slope( ( i + 1 ) * h ) );
        const values = [ 0 ];
        let flux = 0;
        for ( let i = 0; i < n - 1; i++ ) {
            flux += load[ i ];
            values.push( values[ i ] - flux / stiffness );
        }
        requireValue( abs( flux + load[ n - 1 ] ) <= 1e-13, 'Neumann compatibility' );
        const mean = ( v ) => v.reduce( ( a, b ) => a + b, 0 ) * h;
        const shift = alternate ? 1 / 30 - mean( values ) : 0;
        const result = values.map( ( v ) => v + shift );
        requireValue( !alternate || abs( mean( result ) - 1 / 30 ) < 1e-13, 'Mean constraint' );
        let residual = 0,
            error = 0;
        for ( let i = 0; i < n; i++ ) {
            const x = ( i + 0.5 ) * h;
            const closed =
                ( 2 / 3 ) * target( x ) - ( h ** 2 / 3 ) * ( x - 0.5 ) ** 2 - h ** 2 / 12 + h ** 4 / 24;
            const row =
                stiffness * ( 2 * result[ i ] - result[ max( i - 1, 0 ) ] - result[ min( i + 1, n - 1 ) ] );
            residual = max( residual, abs( row - load[ i ] ) );
            error = max( error, abs( result[ i ] - closed - shift ) );
        }
        const peak = max( ...result );
        requireValue( residual < 1e-11 && error < 1e-13, 'Cell residual or closed form' );
        requireValue( abs( peak - shift - ( 1 / 24 - ( h * h ) / 6 ) ) < 1e-13, 'Peak identity' );
        profiles.push( result );
        return [ n, shift, peak, 1 / 16 - peak, residual, error ];
    } );
    // Include all plotted centers. Linear segments guide the eye between them.
    const grid = new Set( [ 0, 1 ] );
    for ( const n of levels ) for ( let i = 0; i < n; i++ ) grid.add( ( i + 0.5 ) / n );
    function sample( a, x ) {
        const u = max( 0, min( a.length - 1, x * a.length - 0.5 ) );
        const i = Math.floor( u );
        return a[ i ] + ( u - i ) * ( a[ min( i + 1, a.length - 1 ) ] - a[ i ] );
    }
    return {
        inputs:
            'δ = h = 1/N · 16, 32 and 1,024 cells · ' +
            ( alternate ? 'mean fixed at 1/30' : 'first cell fixed at zero' ),
        headline: alternate
            ? 'Matching the mean still leaves a different curve'
            : 'The peak tends to 1/24, below the local peak of 1/16',
        method: 'Use the constant kernel. The reflected correction integrates to zero on each cell. Neighboring cell pairs have stiffness 3/(2h). Sum the loads u′(ih) − u′((i+1)h) and solve for each jump. Check every row against its load and every midpoint against the closed form. Lines connect the cell centers. The first-cell offset was inferred from Figure 1. The PDF comparison is separate from this rerun.',
        columns: [ 'Cells', 'Offset', 'Peak', 'Peak gap', 'Max residual', 'Formula error' ],
        rows,
        plot: {
            x: 'x',
            y: 'Value',
            labels: [ 'Local target', ...levels.map( ( n ) => 'N = ' + n ) ],
            points: Array.from( grid )
                .sort( ( a, b ) => a - b )
                .map( ( x ) => [ x, target( x ), ...profiles.map( ( a ) => sample( a, x ) ) ] ),
        },
    };
}

// The browser uses the same pure implementation as the downloadable file.
const cases = {
    'N3-figure-1@1': fixedRatio,
    'N7-result-5@1': tableOne,
    'N7-result-6@1': ( a ) => meshComparison( 2, a ),
    'N7-result-7@1': ( a ) => meshComparison( 3, a ),
};
export function* studySteps( claimId, alternate = false ) {
    requireValue(
        Object.hasOwn( cases, claimId ) && typeof alternate === 'boolean',
        'Unknown numerical case',
    );
    const solveCase = cases[ claimId ];
    const study = solveCase( alternate );
    requireValue(
        study.rows.every(
            ( row ) =>
                row.length === study.columns.length &&
                row.every( ( val ) => val === null || Number.isFinite( val ) ),
        ),
        'Invalid table',
    );
    requireValue(
        study.plot.points.length > 1 &&
            study.plot.points.every(
                ( pt, i, a ) =>
                    pt.length === study.plot.labels.length + 1 &&
                    pt.every( Number.isFinite ) &&
                    ( !i || pt[ 0 ] > a[ i - 1 ][ 0 ] ) &&
                    ( !study.plot.logX || pt[ 0 ] > 0 ) &&
                    ( !study.plot.logY || pt.slice( 1 ).every( ( v ) => v > 0 ) ),
            ),
        'Invalid curve',
    );
    return { claimId, alternate, ...study };
}

export function runStudy( claimId, alternate = false ) {
    const items = studySteps( claimId, alternate );
    let step = items.next();
    while ( !step.done ) step = items.next();
    return step.value;
}
