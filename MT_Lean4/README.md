# Martins–Terras em Lean 4 — projeto de formalização e auditoria

**Base matemática:** manuscrito unificado de Felipe Martins, *Novo teorema candidato global Martins–Terras*, 26/11/2026. Esta transcrição formal é uma contribuição auxiliar à investigação; não é uma prova integral já verificada pelo kernel.

**Status indispensável:** os scripts Lean foram escritos, mas não compilados neste ambiente. Lean, Lake e Elan não estavam instalados; a tentativa de acesso ao GitHub falhou por DNS. Veja `BUILD_STATUS.txt`. A ausência de `sorry` e de declarações `axiom` próprias não elimina as hipóteses explícitas dos teoremas nem garante compilação. A execução de `native_decide` também usa o mecanismo de avaliação nativa do Lean; `Audit.lean` permite inspecionar os axiomas resultantes após compilação.

## Resultado visado

- `H = H₂(log 2 / log 3)`.
- `scalarUpper = 0.939822517403564`.
- `internal = 0.010132`.
- `saving = 0.01013`.
- `alpha = H - saving = 0.9398255271883306348…`.
- `step`: aplicação abreviada `(3a+1)/2` para a ímpar e `a/2` para a par.
- `dyadicCount k`: cardinalidade de entradas em `[2^k,2^(k+1))` sem primeira descida até `3*k`.
- `exceptionalCount X`: cardinalidade de inteiros positivos ≤ X sem primeira descida, não o número de órbitas não convergentes em geral.

O teorema principal é `MartinsTerras.martinsTerras_candidate`:

```lean
theorem martinsTerras_candidate
    (h : AnalyticEnclosures) (red : UniformSectorReduction) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
      (exceptionalCount X : ℝ) ≤ C*(X:ℝ)^alpha
```

Ele possui DUAS hipóteses explícitas. Há também uma versão com a absorção polinomial como hipótese separada, `martinsTerras_global_conditional`, e uma prova proposta dessa absorção usando um lema padrão de limites de Mathlib. O enunciado não constitui demonstração incondicional. Em particular, `UniformSectorReduction` ainda é uma obrigação substancial: formaliza a produção uniforme dos setores e dos majorantes de energia a partir de órbitas reais.

## Organização dos módulos

| Módulo | Conteúdo | Situação |
|---|---|---|
| `Core.lean` | Transformação, iteração, identidade afim, transporte, compatibilidade circular módulo 9 | Scripts de prova não compilados |
| `Circular.lean` | Recorrência multinível com denominador comum inteiro; certificado de nível 4 | A mesma recorrência foi executada em Python; script Lean não compilado |
| `Hamming.lean` | Codificação de máscara previsível e injetividade, funções H₂, F, R | Scripts não compilados; ligação completa com os bits de Collatz pendente |
| `Energy.lean` | Cauchy–Schwarz em Finsets e combinação tripla de expoentes | Scripts não compilados |
| `Scalar.lean` | Constantes reais do artigo, casos I/II, expansão afim, majorante e reserva | Scripts não compilados; hipótese `AnalyticEnclosures` explícita |
| `RationalChecker.lean`, `Numeric.lean` | Verificador racional de séries, operações e transcrição das constantes | 151 verificações reproduzidas por Fraction; script Lean não compilado; correção semântica real pendente |
| `Obligations.lean` | Conjunto excepcional, produto S-ádico, separação mista, redução uniforme | Enunciados de obrigações, não provas dessas obrigações |
| `Separation.lean` | Identidades algébricas de separação, retas excepcionais, diâmetro para D fixado | Scripts não compilados; aplicação uniforme do teorema dos subespaços pendente |
| `EntropyDual.lean` | Prova proposta por Gibbs do majorante dual de entropia, incluindo extremos | Script não compilado |
| `Global.lean` | Transferência por setor, soma de setores, absorção polinomial e soma diádica | Scripts não compilados; conclusão condicional |

A ordem de dependências dos módulos está em `MartinsTerras.lean`. `Audit.lean` contém `#check` e `#print axioms` das declarações centrais. A versão do compilador e de Mathlib está fixada em v4.19.0 para reprodutibilidade; não se presume ser a versão mais recente.

## Como executar

Instale Lean 4/Elan conforme https://leanprover-community.github.io/get_started.html . Abra esta pasta no VS Code com a extensão Lean 4. No PowerShell:

```powershell
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

Ou execute `powershell -ExecutionPolicy Bypass -File .\verificar.ps1`. Em Linux/macOS: `bash verificar.sh`. É necessário acesso à internet no primeiro download. O workflow GitHub Actions incluído é uma opção para auditar a compilação em um ambiente independente; ele não foi executado neste trabalho.

**Não interpretar os comandos como resultado já obtido:** qualquer erro de elaboração, nome de lema, tipo ou API deve ser corrigido antes de se afirmar que a formalização parcial foi verificada. Verifique o relatório de `#print axioms`; os parâmetros de tipo Prop (hipóteses) não aparecem nessa lista como axiomas globais, mas permanecem no tipo do teorema.

## Certificados reproduzíveis

```bash
python -m pip install mpmath
python certificados/circular.py
python certificados/corte_minimo.py
python certificados/corte_misto.py
python certificados/circular_inteiro.py
python certificados/racional_exato.py
```

Os cinco programas foram executados nesta preparação. Os arquivos TXT registram as saídas. `racional_exato.py` só usa a biblioteca padrão e `Fraction`; gera também `MartinsTerras/Numeric.lean`. Em particular, certifica externamente os 12 limites de `AnalyticEnclosures` usando operações racionais e caudas explícitas. Isso não preenche automaticamente a estrutura Prop no Lean: falta provar a correção do verificador para os reais de Mathlib.

### Certificado racional independente

Usa arredondamento exterior em uma grade racional de denominador 10^36. Para `1 ≤ x ≤ 2`, `u=(x-1)/(x+1)`, usa

```
log x = 2 Σ_{j≥0} u^(2j+1)/(2j+1)
S = 2 Σ_{j=0}^{63} u^(2j+1)/(2j+1)
S ≤ log x ≤ S + 2u^129/(129(1-u²)).
```

O resto decorre da série geométrica; outros argumentos são reduzidos por potências de dois. Para `0 ≤ v ≤ 1`, a série de exp é truncada após o termo de ordem 63 e majorada pela cauda `2*v^64/64!` (razões subsequentes no máximo 1/65). Para outros argumentos escala-se por potências de dois, eleva-se o intervalo à potência correspondente e, se negativo, inverte-se o intervalo. Todas as decisões em Python são racionais. O verificador Lean recalcula essas relações de aritmética finita, mas não demonstra ainda a validade dos restos para `Real.log` e `Real.exp`.

A recorrência circular usa

```
D_0=5; N_0=[0,3,5]
D_b=D_(b-1)*(5^P-3^P), P=2*3^b
N_b(c)=Σ_j 3^j*5^(P-j)*N_(b-1)((t-1)/3),
t=2^(j+1)c mod 3^(b+1), t mod 3=1, t mod 9≠1.
```

Foram verificadas exatamente as 162 unidades módulo 243, pela desigualdade `2000*5*N_4(c) < 2653*D_4*potentialNum(c)`. Falta ainda formalizar a identificação do operador racional finito com a soma infinita de caminhos reversos e a dedução da cota assintótica de multiplicidade.

## Roteiro para fechar a prova integral

1. Compilar os scripts, reparar erros de elaboração e fixar o manifesto Lake. Executar auditoria de axiomas.
2. Provar a correção semântica dos verificadores de intervalos (log/exp, monotonicidade, arredondamento), produzindo `AnalyticEnclosures` sem hipótese externa. As cotas de Taylor de Mathlib são um ponto de partida.
3. Formalizar a bijeção triangular das paridades módulo 2^k e a correspondência das duas listas de Hamming com a trajetória de uma diferença fixa; provar o limite combinatório e a estimativa binomial de entropia, inclusive pesos extremos.
4. Provar as estimativas de correção afim para resistentes e a existência do corte pelo mínimo futuro, com tratamento de blocos vazios, arredondamentos e parâmetros-limite.
5. Formalizar ou importar o teorema dos subespaços S-ádico preciso (`SubspaceInput`), e demonstrar a partir dele a separação direta e mista uniformemente. Provar a normalização primitiva, estimativas das alturas, exclusão das retas e contagem dos pontos separados. Não trocar isso pela suposição da conclusão sobre Collatz.
6. Provar a contagem nos três sentidos, a cobertura polinomial dos setores, a transferência para `B_k` e os erros uniformes. O objetivo formal é produzir `UniformSectorReduction` a partir das definições de `orbit`, `dyadicCount` e dos lemas anteriores, não simplesmente postular essa propriedade.
7. Reunir essas provas no teorema principal e remover as hipóteses. Só depois de `lake build` e de auditoria dos axiomas é adequado chamar o resultado de formalização integral. Mesmo então, o resultado não é uma prova da conjectura de Collatz.

## Referências técnicas

- Mathlib: https://leanprover-community.github.io/mathlib4_docs/
- Documentação de Lean: https://lean-lang.org/documentation/
- Manuscrito unificado e certificados originais: fornecidos na mesma investigação. Os números permanecem os do manuscrito; nenhuma nova economia global é anunciada aqui.
