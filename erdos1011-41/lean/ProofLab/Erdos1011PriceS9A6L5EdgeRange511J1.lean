import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange511J1Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (229 ≤ J ∧ J < 458))
def erdos1011PriceS9A6L5EdgeRange511J1Table : List Erdos1011PriceWitness := [
  ⟨511, 229, 2, 8, 84⟩,
  ⟨511, 232, 2, 8, 72⟩,
  ⟨511, 233, 2, 8, 84⟩,
  ⟨511, 234, 2, 8, 84⟩,
  ⟨511, 240, 2, 8, 72⟩,
  ⟨511, 242, 2, 8, 84⟩,
  ⟨511, 244, 2, 8, 84⟩,
  ⟨511, 256, 2, 2, 18⟩,
  ⟨511, 257, 2, 4, 36⟩,
  ⟨511, 258, 2, 4, 36⟩,
  ⟨511, 260, 2, 4, 36⟩,
  ⟨511, 261, 2, 6, 54⟩,
  ⟨511, 264, 2, 4, 36⟩,
  ⟨511, 265, 2, 6, 54⟩,
  ⟨511, 266, 2, 6, 54⟩,
  ⟨511, 272, 2, 4, 36⟩,
  ⟨511, 274, 2, 6, 54⟩,
  ⟨511, 276, 2, 6, 54⟩,
  ⟨511, 288, 2, 4, 36⟩,
  ⟨511, 289, 2, 6, 54⟩,
  ⟨511, 290, 2, 6, 54⟩,
  ⟨511, 292, 2, 6, 54⟩,
  ⟨511, 293, 2, 6, 72⟩,
  ⟨511, 296, 2, 6, 54⟩,
  ⟨511, 297, 2, 6, 72⟩,
  ⟨511, 298, 2, 6, 72⟩,
  ⟨511, 304, 2, 6, 54⟩,
  ⟨511, 306, 2, 6, 72⟩,
  ⟨511, 308, 2, 6, 72⟩,
  ⟨511, 320, 2, 4, 36⟩,
  ⟨511, 321, 2, 6, 54⟩,
  ⟨511, 322, 2, 6, 54⟩,
  ⟨511, 324, 2, 6, 54⟩,
  ⟨511, 325, 2, 6, 72⟩,
  ⟨511, 328, 2, 6, 54⟩,
  ⟨511, 329, 2, 6, 72⟩,
  ⟨511, 330, 2, 6, 72⟩,
  ⟨511, 336, 2, 6, 54⟩,
  ⟨511, 338, 2, 6, 72⟩,
  ⟨511, 340, 2, 6, 72⟩,
  ⟨511, 352, 2, 6, 54⟩,
  ⟨511, 353, 2, 8, 72⟩,
  ⟨511, 354, 2, 8, 72⟩,
  ⟨511, 356, 2, 8, 72⟩,
  ⟨511, 357, 2, 8, 84⟩,
  ⟨511, 360, 2, 8, 72⟩,
  ⟨511, 361, 2, 8, 84⟩,
  ⟨511, 362, 2, 8, 84⟩,
  ⟨511, 368, 2, 8, 72⟩,
  ⟨511, 370, 2, 8, 84⟩,
  ⟨511, 372, 2, 8, 84⟩,
  ⟨511, 384, 2, 4, 36⟩,
  ⟨511, 385, 2, 6, 54⟩,
  ⟨511, 386, 2, 6, 54⟩,
  ⟨511, 388, 2, 6, 54⟩,
  ⟨511, 389, 2, 6, 72⟩,
  ⟨511, 392, 2, 6, 54⟩,
  ⟨511, 393, 2, 6, 72⟩,
  ⟨511, 394, 2, 6, 72⟩,
  ⟨511, 400, 2, 6, 54⟩,
  ⟨511, 402, 2, 6, 72⟩,
  ⟨511, 404, 2, 6, 72⟩,
  ⟨511, 416, 2, 6, 54⟩,
  ⟨511, 417, 2, 8, 72⟩,
  ⟨511, 418, 2, 8, 72⟩,
  ⟨511, 420, 2, 8, 72⟩,
  ⟨511, 421, 2, 8, 84⟩,
  ⟨511, 424, 2, 8, 72⟩,
  ⟨511, 425, 2, 8, 84⟩,
  ⟨511, 426, 2, 8, 84⟩,
  ⟨511, 432, 2, 8, 72⟩,
  ⟨511, 434, 2, 8, 84⟩,
  ⟨511, 436, 2, 8, 84⟩,
  ⟨511, 448, 2, 6, 54⟩,
  ⟨511, 449, 2, 8, 72⟩,
  ⟨511, 450, 2, 8, 72⟩,
  ⟨511, 452, 2, 8, 72⟩,
  ⟨511, 453, 2, 8, 84⟩,
  ⟨511, 456, 2, 8, 72⟩,
  ⟨511, 457, 2, 8, 84⟩]

theorem erdos1011PriceS9A6L5EdgeRange511J1Keys : erdos1011PriceS9A6L5EdgeRange511J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange511J1Domain 511 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange511J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange511J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange511J1 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 229 ≤ J ∧ J < 458)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange511J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange511J1Keys erdos1011PriceS9A6L5EdgeRange511J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange511J1
