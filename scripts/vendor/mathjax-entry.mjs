// The browser uses native MathML. Only TeX input, AMS and the safe serializer are needed.
import { liteAdaptor } from '@mathjax/src/js/adaptors/liteAdaptor.js';
import { STATE } from '@mathjax/src/js/core/MathItem.js';
import { SerializedMmlVisitor } from '@mathjax/src/js/core/MmlTree/SerializedMmlVisitor.js';
import { RegisterHTMLHandler } from '@mathjax/src/js/handlers/html.js';
import { TeX } from '@mathjax/src/js/input/tex.js';
import '@mathjax/src/js/input/tex/base/BaseConfiguration.js';
import '@mathjax/src/js/input/tex/ams/AmsConfiguration.js';
import { mathjax } from '@mathjax/src/js/mathjax.js';
import { FontData } from '@mathjax/src/js/output/common/FontData.js';
import { SafeHandler } from '@mathjax/src/js/ui/safe/SafeHandler.js';

const alphabets = new FontData();

function variantLetter( character, alphabet ) {
    const code = character.codePointAt( 0 );
    // Inherited entries are visual fallbacks from another alphabet.
    const replacement = Object.hasOwn( alphabet, code ) && alphabet[ code ][ 3 ]?.smp;
    return replacement ? String.fromCodePoint( replacement ) : character;
}

class NativeMathMLSerializer extends SerializedMmlVisitor {
    visitTextNode( node, indentation ) {
        const attribute = node.parent.attributes.getExplicit( 'mathvariant' );
        const variant = SerializedMmlVisitor.variants[ attribute ] || attribute;
        const alphabet = alphabets.getVariant( variant )?.chars;

        if ( !alphabet || variant === 'normal' ) {
            return super.visitTextNode( node, indentation );
        }

        const letters = Array.from( node.getText(), ( character ) =>
            variantLetter( character, alphabet ),
        );
        return this.quoteHTML( letters.join( '' ) );
    }
}

SafeHandler( RegisterHTMLHandler( liteAdaptor() ) );

const input = new TeX( {
    packages: [ 'base', 'ams' ],
    formatError( _input, error ) {
        throw error;
    },
} );
const document = mathjax.document( '', {
    InputJax: input,
    safeOptions: {
        allow: { URLs: 'none', classes: 'none', cssIDs: 'none', styles: 'none' },
    },
} );
const serializer = new NativeMathMLSerializer();

export function texToMathML( formula, display ) {
    // Each atlas expression has its own TeX numbering and label scope.
    input.reset();
    const tree = document.convert( formula, { display, end: STATE.CONVERT } );
    return serializer.visitTree( tree );
}
