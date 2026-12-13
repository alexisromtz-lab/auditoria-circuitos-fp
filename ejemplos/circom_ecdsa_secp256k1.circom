// @zk-audit fuente=circom campo=secp256k1 w=64 m=4 b=18 N=16 r=0
pragma circom 2.0.0;

// Recorte representativo de circom-ecdsa: CheckCarryToZero(maxBits, m, k)
// con m_carry compartido entre plantillas del mismo circuito.
template CheckCarryToZero(maxBits, m, k) {
    signal input in;
    signal output out;
    // ... restricciones Num2Bits(maxBits + m) ...
}

template Secp256k1Add() {
    // grado cubico 200: m_carry = 200 + 46 = 246
    component c200 = CheckCarryToZero(64, 246, 6);
    // grado cubico 199: m_carry = 245
    component c199 = CheckCarryToZero(64, 245, 6);
    // grado cubico 197: m_carry = 243
    component c197 = CheckCarryToZero(64, 243, 6);
    // grado cuadratico 132: m_carry = 132 + 36 = 168
    component c132 = CheckCarryToZero(64, 168, 5);
}
