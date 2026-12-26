import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range853Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range853Table : List Erdos1011PriceWitness := [
  ⟨853, 1, 8, 6, 54⟩,
  ⟨853, 4, 8, 4, 52⟩,
  ⟨853, 5, 8, 6, 86⟩,
  ⟨853, 16, 8, 6, 54⟩,
  ⟨853, 20, 8, 6, 86⟩,
  ⟨853, 64, 8, 8, 54⟩,
  ⟨853, 65, 8, 8, 88⟩,
  ⟨853, 68, 8, 8, 86⟩,
  ⟨853, 69, 8, 8, 106⟩,
  ⟨853, 80, 8, 8, 88⟩,
  ⟨853, 84, 8, 8, 106⟩,
  ⟨853, 256, 8, 8, 54⟩,
  ⟨853, 257, 8, 8, 88⟩,
  ⟨853, 260, 8, 8, 86⟩,
  ⟨853, 261, 8, 8, 106⟩,
  ⟨853, 272, 8, 8, 88⟩,
  ⟨853, 276, 8, 8, 106⟩,
  ⟨853, 320, 6, 10, 84⟩,
  ⟨853, 321, 6, 10, 98⟩,
  ⟨853, 324, 6, 10, 100⟩,
  ⟨853, 325, 6, 10, 102⟩,
  ⟨853, 336, 6, 10, 98⟩,
  ⟨853, 340, 6, 10, 102⟩,
  ⟨853, 512, 8, 8, 54⟩,
  ⟨853, 513, 8, 8, 88⟩,
  ⟨853, 516, 8, 8, 86⟩,
  ⟨853, 517, 8, 8, 106⟩,
  ⟨853, 528, 8, 8, 88⟩,
  ⟨853, 532, 8, 8, 106⟩,
  ⟨853, 576, 6, 10, 84⟩,
  ⟨853, 577, 6, 10, 98⟩,
  ⟨853, 580, 6, 10, 100⟩,
  ⟨853, 581, 6, 10, 102⟩,
  ⟨853, 592, 6, 10, 98⟩,
  ⟨853, 596, 6, 10, 102⟩,
  ⟨853, 768, 6, 10, 84⟩,
  ⟨853, 769, 6, 10, 98⟩,
  ⟨853, 772, 6, 10, 100⟩,
  ⟨853, 773, 6, 10, 102⟩,
  ⟨853, 784, 6, 10, 98⟩,
  ⟨853, 788, 6, 10, 102⟩,
  ⟨853, 832, 4, 10, 88⟩,
  ⟨853, 833, 4, 10, 84⟩,
  ⟨853, 836, 4, 10, 92⟩,
  ⟨853, 837, 4, 10, 80⟩,
  ⟨853, 848, 4, 10, 84⟩,
  ⟨853, 852, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range853Keys : erdos1011PriceS10A5L5Range853Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range853Domain 853 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range853Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range853Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range853 {R J : Nat}
    (hR : 853 ≤ R ∧ R < 854) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range853Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range853Keys erdos1011PriceS10A5L5Range853Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range853
