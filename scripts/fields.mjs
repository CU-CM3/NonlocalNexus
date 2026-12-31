export function paperGroupName( paper ) {
    return ( typeof paper.cluster === 'string' && paper.cluster.trim() ) || 'Unassigned';
}
export const importanceLevels = [
    { key: 'context', label: 'Background', width: 1.4 },
    { key: 'close', label: 'Close', width: 2.5 },
    { key: 'central', label: 'Central', width: 6 },
];

export function importanceScore( connection ) {
    return (
        connection.importanceScore ??
        Math.max( 1, 1 + importanceLevels.findIndex( ( level ) => level.key === connection.importance ) )
    );
}

export function normalizeDoi( value ) {
    const doi = String( value || '' )
        .trim()
        .replace( /^https?:\/\/(?:dx\.)?doi\.org\//i, '' )
        .replace( /^doi:\s*/i, '' );
    try {
        return decodeURIComponent( doi ).toLowerCase();
    } catch {
        return doi.toLowerCase();
    }
}
