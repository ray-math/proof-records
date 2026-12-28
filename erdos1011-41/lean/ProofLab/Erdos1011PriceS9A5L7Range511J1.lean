import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range511J1Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (324 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range511J1Table : List Erdos1011PriceWitness := [
  ⟨511, 324, 2, 6, 54⟩,
  ⟨511, 328, 2, 6, 54⟩,
  ⟨511, 330, 2, 6, 68⟩,
  ⟨511, 336, 2, 6, 54⟩,
  ⟨511, 338, 2, 6, 68⟩,
  ⟨511, 340, 2, 6, 68⟩,
  ⟨511, 384, 2, 4, 36⟩,
  ⟨511, 385, 2, 6, 54⟩,
  ⟨511, 386, 2, 6, 54⟩,
  ⟨511, 388, 2, 6, 54⟩,
  ⟨511, 389, 2, 6, 70⟩,
  ⟨511, 392, 2, 6, 54⟩,
  ⟨511, 393, 2, 6, 68⟩,
  ⟨511, 394, 2, 6, 70⟩,
  ⟨511, 400, 2, 6, 54⟩,
  ⟨511, 401, 2, 6, 68⟩,
  ⟨511, 402, 2, 6, 68⟩,
  ⟨511, 404, 2, 6, 70⟩,
  ⟨511, 405, 2, 8, 82⟩,
  ⟨511, 416, 2, 6, 54⟩,
  ⟨511, 417, 2, 6, 70⟩,
  ⟨511, 418, 2, 6, 68⟩,
  ⟨511, 420, 2, 6, 68⟩,
  ⟨511, 421, 2, 8, 82⟩,
  ⟨511, 424, 2, 6, 70⟩,
  ⟨511, 425, 2, 8, 82⟩,
  ⟨511, 426, 2, 8, 82⟩,
  ⟨511, 448, 2, 6, 54⟩,
  ⟨511, 450, 2, 6, 70⟩,
  ⟨511, 452, 2, 6, 68⟩,
  ⟨511, 456, 2, 6, 68⟩,
  ⟨511, 458, 2, 8, 82⟩,
  ⟨511, 464, 2, 6, 70⟩,
  ⟨511, 466, 2, 8, 82⟩,
  ⟨511, 468, 2, 8, 82⟩]

theorem erdos1011PriceS9A5L7Range511J1Keys : erdos1011PriceS9A5L7Range511J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range511J1Domain 511 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range511J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range511J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range511J1 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hJrange : 324 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A5L7Range511J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range511J1Keys erdos1011PriceS9A5L7Range511J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range511J1
