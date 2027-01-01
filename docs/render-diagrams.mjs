// Edit the .mmd files here to update the diagrams in both branch READMEs.
// Run from main with Google Chrome installed. The web reader needs neither package.
// npm install --prefix docs --no-save --ignore-scripts mermaid@11.17.2 playwright-core@1.56.1
// node docs/render-diagrams.mjs
import { readFile, writeFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import { chromium } from 'playwright-core';

const images = new Map();
const browser = await chromium.launch( { channel: 'chrome' } );
try {
    const page = await browser.newPage( { deviceScaleFactor: 2, serviceWorkers: 'block' } );
    await page.route( '**/*', ( route ) => route.abort() );
    await page.setContent( '<!doctype html><main></main>' );
    await page.addScriptTag( {
        path: fileURLToPath( import.meta.resolve( 'mermaid/dist/mermaid.min.js' ) ),
    } );
    for ( const name of [ 'architecture', 'submission' ] ) {
        const source = await readFile( new URL( name + '.mmd', import.meta.url ), 'utf8' );
        for ( const theme of [ 'default', 'dark' ] ) {
            await page.evaluate(
                async ( { source, theme, name } ) => {
                    const box = document.querySelector( 'main' );
                    box.replaceChildren();
                    window.mermaid.initialize( {
                        startOnLoad: false,
                        securityLevel: 'strict',
                        theme,
                    } );
                    const { svg } = await window.mermaid.render( name + '-' + theme, source );
                    box.innerHTML = svg;
                    await document.fonts.ready;
                },
                { source, theme, name },
            );
            const file = name + ( theme === 'dark' ? '-dark.png' : '.png' );
            const image = await page.locator( 'main > svg' ).screenshot( { omitBackground: true } );
            images.set( new URL( file, import.meta.url ), image );
        }
    }
} finally {
    await browser.close();
}
for ( const [ file, image ] of images ) await writeFile( file, image );
