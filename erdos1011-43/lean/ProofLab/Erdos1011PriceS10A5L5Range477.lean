import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range477Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range477Table : List Erdos1011PriceWitness := [
  ⟨477, 1, 6, 4, 52⟩,
  ⟨477, 4, 6, 4, 52⟩,
  ⟨477, 5, 6, 6, 84⟩,
  ⟨477, 8, 6, 6, 52⟩,
  ⟨477, 9, 6, 6, 84⟩,
  ⟨477, 16, 6, 6, 52⟩,
  ⟨477, 20, 6, 6, 84⟩,
  ⟨477, 64, 6, 6, 52⟩,
  ⟨477, 65, 6, 6, 84⟩,
  ⟨477, 68, 6, 6, 84⟩,
  ⟨477, 69, 6, 8, 106⟩,
  ⟨477, 72, 6, 8, 84⟩,
  ⟨477, 73, 6, 8, 106⟩,
  ⟨477, 80, 6, 8, 84⟩,
  ⟨477, 84, 6, 8, 106⟩,
  ⟨477, 128, 6, 6, 52⟩,
  ⟨477, 129, 6, 6, 84⟩,
  ⟨477, 132, 6, 6, 84⟩,
  ⟨477, 133, 6, 8, 106⟩,
  ⟨477, 136, 6, 8, 84⟩,
  ⟨477, 137, 6, 8, 106⟩,
  ⟨477, 144, 6, 8, 84⟩,
  ⟨477, 148, 6, 8, 106⟩,
  ⟨477, 192, 6, 8, 84⟩,
  ⟨477, 193, 6, 8, 106⟩,
  ⟨477, 196, 6, 8, 106⟩,
  ⟨477, 197, 5, 10, 118⟩,
  ⟨477, 200, 4, 10, 104⟩,
  ⟨477, 201, 4, 10, 112⟩,
  ⟨477, 208, 4, 10, 104⟩,
  ⟨477, 212, 4, 10, 112⟩,
  ⟨477, 256, 6, 6, 52⟩,
  ⟨477, 257, 6, 6, 84⟩,
  ⟨477, 260, 6, 6, 84⟩,
  ⟨477, 261, 6, 8, 106⟩,
  ⟨477, 264, 6, 8, 84⟩,
  ⟨477, 265, 6, 8, 106⟩,
  ⟨477, 272, 6, 8, 84⟩,
  ⟨477, 276, 6, 8, 106⟩,
  ⟨477, 320, 6, 8, 84⟩,
  ⟨477, 321, 6, 8, 106⟩,
  ⟨477, 324, 6, 8, 106⟩,
  ⟨477, 325, 5, 10, 118⟩,
  ⟨477, 328, 4, 10, 104⟩,
  ⟨477, 329, 4, 10, 112⟩,
  ⟨477, 336, 4, 10, 104⟩,
  ⟨477, 340, 4, 10, 112⟩,
  ⟨477, 384, 6, 8, 84⟩,
  ⟨477, 385, 6, 8, 106⟩,
  ⟨477, 388, 6, 8, 106⟩,
  ⟨477, 389, 5, 10, 118⟩,
  ⟨477, 392, 4, 10, 104⟩,
  ⟨477, 393, 4, 10, 112⟩,
  ⟨477, 400, 4, 10, 104⟩,
  ⟨477, 404, 4, 10, 112⟩,
  ⟨477, 448, 4, 10, 102⟩,
  ⟨477, 449, 4, 10, 110⟩,
  ⟨477, 452, 4, 10, 110⟩,
  ⟨477, 453, 4, 10, 110⟩,
  ⟨477, 456, 4, 10, 102⟩,
  ⟨477, 457, 4, 10, 102⟩,
  ⟨477, 464, 4, 10, 102⟩,
  ⟨477, 468, 4, 10, 102⟩]

theorem erdos1011PriceS10A5L5Range477Keys : erdos1011PriceS10A5L5Range477Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range477Domain 477 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range477Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range477Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range477 {R J : Nat}
    (hR : 477 ≤ R ∧ R < 478) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range477Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range477Keys erdos1011PriceS10A5L5Range477Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range477
