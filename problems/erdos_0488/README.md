# Erdős #488: notas de trabajo

**Enunciado.** Sea A finito y B el conjunto de sus múltiplos. ¿Se cumple |B∩[1,m]|/m < 2·|B∩[1,n]|/n para todo m > n ≥ max A?

**Estado: búsqueda sin contraejemplo.**

- El caso extremo es A = {a} con n = 2a − 1: el cociente vale (2a−1)/a → 2, sin llegar a 2.
- `scripts/erdos488/s488.py`: búsqueda exhaustiva sobre los A primitivos ⊆ [2,18] con 2–5 elementos, más hill-climbing con elementos < 60. Ningún A con varios elementos supera a los de un solo elemento; el mejor es {17,18} con 1,884.
- Dos ideas de prueba que fallan:
  1. Descomponer por el menor generador da conjuntos cribados con cociente local > 2 (por ejemplo, coprimos con 6 en x → 5⁻, y = 7).
  2. Usar el mayor divisor en B∩[1,n] cuenta en exceso del orden de log log n.
