import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange511J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (229 ≤ J ∧ J < 458))
def erdos1011PriceS10A6L5StarRange511J1Table : List Erdos1011PriceWitness := [
  ⟨511, 229, 2, 10, 114⟩,
  ⟨511, 232, 3, 8, 102⟩,
  ⟨511, 233, 2, 10, 114⟩,
  ⟨511, 234, 2, 10, 114⟩,
  ⟨511, 240, 3, 8, 102⟩,
  ⟨511, 242, 2, 10, 114⟩,
  ⟨511, 244, 2, 10, 114⟩,
  ⟨511, 256, 3, 3, 36⟩,
  ⟨511, 257, 3, 5, 60⟩,
  ⟨511, 258, 3, 5, 60⟩,
  ⟨511, 260, 3, 5, 60⟩,
  ⟨511, 261, 3, 7, 82⟩,
  ⟨511, 264, 3, 5, 60⟩,
  ⟨511, 265, 3, 7, 82⟩,
  ⟨511, 266, 3, 7, 82⟩,
  ⟨511, 272, 3, 5, 60⟩,
  ⟨511, 274, 3, 7, 82⟩,
  ⟨511, 276, 3, 7, 82⟩,
  ⟨511, 288, 3, 5, 60⟩,
  ⟨511, 289, 3, 7, 82⟩,
  ⟨511, 290, 3, 7, 82⟩,
  ⟨511, 292, 3, 7, 82⟩,
  ⟨511, 293, 3, 8, 101⟩,
  ⟨511, 296, 3, 7, 82⟩,
  ⟨511, 297, 3, 8, 101⟩,
  ⟨511, 298, 3, 8, 101⟩,
  ⟨511, 304, 3, 7, 82⟩,
  ⟨511, 306, 3, 8, 101⟩,
  ⟨511, 308, 3, 8, 101⟩,
  ⟨511, 320, 3, 5, 60⟩,
  ⟨511, 321, 3, 7, 82⟩,
  ⟨511, 322, 3, 7, 82⟩,
  ⟨511, 324, 3, 7, 82⟩,
  ⟨511, 325, 3, 8, 101⟩,
  ⟨511, 328, 3, 7, 82⟩,
  ⟨511, 329, 3, 8, 101⟩,
  ⟨511, 330, 3, 8, 101⟩,
  ⟨511, 336, 3, 7, 82⟩,
  ⟨511, 338, 3, 8, 101⟩,
  ⟨511, 340, 3, 8, 101⟩,
  ⟨511, 352, 3, 7, 82⟩,
  ⟨511, 353, 3, 8, 102⟩,
  ⟨511, 354, 3, 8, 102⟩,
  ⟨511, 356, 3, 8, 102⟩,
  ⟨511, 357, 2, 10, 114⟩,
  ⟨511, 360, 3, 8, 102⟩,
  ⟨511, 361, 2, 10, 114⟩,
  ⟨511, 362, 2, 10, 114⟩,
  ⟨511, 368, 3, 8, 102⟩,
  ⟨511, 370, 2, 10, 114⟩,
  ⟨511, 372, 2, 10, 114⟩,
  ⟨511, 384, 3, 5, 60⟩,
  ⟨511, 385, 3, 7, 82⟩,
  ⟨511, 386, 3, 7, 82⟩,
  ⟨511, 388, 3, 7, 82⟩,
  ⟨511, 389, 3, 8, 101⟩,
  ⟨511, 392, 3, 7, 82⟩,
  ⟨511, 393, 3, 8, 101⟩,
  ⟨511, 394, 3, 8, 101⟩,
  ⟨511, 400, 3, 7, 82⟩,
  ⟨511, 402, 3, 8, 101⟩,
  ⟨511, 404, 3, 8, 101⟩,
  ⟨511, 416, 3, 7, 82⟩,
  ⟨511, 417, 3, 8, 102⟩,
  ⟨511, 418, 3, 8, 102⟩,
  ⟨511, 420, 3, 8, 102⟩,
  ⟨511, 421, 2, 10, 114⟩,
  ⟨511, 424, 3, 8, 102⟩,
  ⟨511, 425, 2, 10, 114⟩,
  ⟨511, 426, 2, 10, 114⟩,
  ⟨511, 432, 3, 8, 102⟩,
  ⟨511, 434, 2, 10, 114⟩,
  ⟨511, 436, 2, 10, 114⟩,
  ⟨511, 448, 3, 7, 82⟩,
  ⟨511, 449, 3, 8, 102⟩,
  ⟨511, 450, 3, 8, 102⟩,
  ⟨511, 452, 3, 8, 102⟩,
  ⟨511, 453, 2, 10, 114⟩,
  ⟨511, 456, 3, 8, 102⟩,
  ⟨511, 457, 2, 10, 114⟩]

theorem erdos1011PriceS10A6L5StarRange511J1Keys : erdos1011PriceS10A6L5StarRange511J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange511J1Domain 511 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange511J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange511J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange511J1 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 229 ≤ J ∧ J < 458)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange511J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange511J1Keys erdos1011PriceS10A6L5StarRange511J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange511J1
