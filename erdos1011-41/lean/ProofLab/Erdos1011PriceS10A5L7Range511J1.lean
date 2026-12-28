import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range511J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (324 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range511J1Table : List Erdos1011PriceWitness := [
  ⟨511, 324, 3, 6, 82⟩,
  ⟨511, 328, 3, 6, 82⟩,
  ⟨511, 330, 3, 8, 99⟩,
  ⟨511, 336, 3, 7, 82⟩,
  ⟨511, 338, 3, 8, 99⟩,
  ⟨511, 340, 3, 8, 99⟩,
  ⟨511, 384, 3, 5, 60⟩,
  ⟨511, 385, 3, 7, 82⟩,
  ⟨511, 386, 3, 7, 82⟩,
  ⟨511, 388, 3, 7, 82⟩,
  ⟨511, 389, 3, 8, 99⟩,
  ⟨511, 392, 3, 7, 82⟩,
  ⟨511, 393, 3, 8, 99⟩,
  ⟨511, 394, 3, 8, 99⟩,
  ⟨511, 400, 3, 7, 82⟩,
  ⟨511, 401, 3, 8, 99⟩,
  ⟨511, 402, 3, 8, 99⟩,
  ⟨511, 404, 3, 8, 99⟩,
  ⟨511, 405, 2, 10, 112⟩,
  ⟨511, 416, 3, 7, 82⟩,
  ⟨511, 417, 3, 8, 99⟩,
  ⟨511, 418, 3, 8, 99⟩,
  ⟨511, 420, 3, 8, 99⟩,
  ⟨511, 421, 2, 10, 112⟩,
  ⟨511, 424, 3, 8, 99⟩,
  ⟨511, 425, 2, 10, 112⟩,
  ⟨511, 426, 2, 10, 112⟩,
  ⟨511, 448, 3, 7, 82⟩,
  ⟨511, 450, 3, 8, 99⟩,
  ⟨511, 452, 3, 8, 99⟩,
  ⟨511, 456, 3, 8, 99⟩,
  ⟨511, 458, 2, 10, 112⟩,
  ⟨511, 464, 3, 8, 99⟩,
  ⟨511, 466, 2, 10, 112⟩,
  ⟨511, 468, 2, 10, 112⟩]

theorem erdos1011PriceS10A5L7Range511J1Keys : erdos1011PriceS10A5L7Range511J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range511J1Domain 511 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range511J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range511J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range511J1 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 324 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range511J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range511J1Keys erdos1011PriceS10A5L7Range511J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range511J1
