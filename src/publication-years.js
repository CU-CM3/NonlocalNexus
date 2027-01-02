const defaultEnd = 2021;

// Keep the slider scale independent of the visible papers. A collection with
// only newer papers still needs an empty initial view and a usable slider.
export function publicationYears( papers ) {
    const counts = new Map();
    for ( const { year } of papers ) counts.set( year, ( counts.get( year ) || 0 ) + 1 );
    const first = Math.min( defaultEnd, ...counts.keys() );
    const last = counts.size ? Math.max( ...counts.keys() ) : defaultEnd;
    return { first, last, counts, initial: { first, last: Math.min( defaultEnd, last ) } };
}

export function inYearRange( year, { first, last } ) {
    return year >= first && year <= last;
}

export function yearRangeLabel( { first, last } ) {
    return first === last ? String( first ) : first + '–' + last;
}

// The maps use both paper links and dependencies between results. Keep a
// connection only when both of its endpoints belong to this interval.
export function mapDataForYears( data, range ) {
    const papers = data.papers.filter( ( paper ) => inYearRange( paper.year, range ) );
    if ( papers.length === data.papers.length ) return data;
    const ids = new Set( papers.map( ( paper ) => paper.id ) );
    const belongs = ( item ) => ids.has( item.paperId );
    const tasks = data.tasks.filter( belongs );
    const claims = data.claims.filter( belongs );
    for ( const item of tasks ) ids.add( item.id );
    for ( const item of claims ) ids.add( item.id );
    const connected = ( link ) => ids.has( link.from ) && ids.has( link.to );
    return {
        ...data,
        papers,
        tasks,
        claims,
        edges: data.edges.filter( connected ),
        relations: data.relations?.filter( connected ),
    };
}
