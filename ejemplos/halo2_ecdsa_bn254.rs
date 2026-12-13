// @zk-audit fuente=halo2 campo=bn254 w=88 m=3 b=18 N=16 r=0
// Recorte representativo de halo2-lib: aritmetica FF sobre BN254 con
// descomposicion 88x3 (3 limbos de 88 bits) y lookup b=18.
// CRTInteger / OverflowInteger: Q*M + R = V con carry modular.
use halo2_base::utils::BigPrimeField;
use halo2_base::AssignedValue;

pub struct Config {
    // 3 limbos de 88 bits (umba), lookup de 18 bits
}
