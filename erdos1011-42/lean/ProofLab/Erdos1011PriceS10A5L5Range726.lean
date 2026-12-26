import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range726Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range726Table : List Erdos1011PriceWitness := [
  ⟨726, 2, 8, 6, 54⟩,
  ⟨726, 4, 8, 6, 54⟩,
  ⟨726, 16, 8, 4, 52⟩,
  ⟨726, 18, 8, 6, 86⟩,
  ⟨726, 20, 8, 6, 86⟩,
  ⟨726, 64, 8, 8, 54⟩,
  ⟨726, 66, 8, 8, 88⟩,
  ⟨726, 68, 8, 8, 88⟩,
  ⟨726, 80, 8, 8, 86⟩,
  ⟨726, 82, 8, 8, 106⟩,
  ⟨726, 84, 8, 8, 106⟩,
  ⟨726, 128, 8, 8, 54⟩,
  ⟨726, 130, 8, 8, 88⟩,
  ⟨726, 132, 8, 8, 88⟩,
  ⟨726, 144, 8, 8, 86⟩,
  ⟨726, 146, 8, 8, 106⟩,
  ⟨726, 148, 8, 8, 106⟩,
  ⟨726, 192, 6, 10, 84⟩,
  ⟨726, 194, 6, 10, 98⟩,
  ⟨726, 196, 6, 10, 98⟩,
  ⟨726, 208, 6, 10, 100⟩,
  ⟨726, 210, 6, 10, 102⟩,
  ⟨726, 212, 6, 10, 102⟩,
  ⟨726, 512, 8, 8, 54⟩,
  ⟨726, 514, 8, 8, 88⟩,
  ⟨726, 516, 8, 8, 88⟩,
  ⟨726, 528, 8, 8, 86⟩,
  ⟨726, 530, 8, 8, 106⟩,
  ⟨726, 532, 8, 8, 106⟩,
  ⟨726, 576, 6, 10, 84⟩,
  ⟨726, 578, 6, 10, 98⟩,
  ⟨726, 580, 6, 10, 98⟩,
  ⟨726, 592, 6, 10, 100⟩,
  ⟨726, 594, 6, 10, 102⟩,
  ⟨726, 596, 6, 10, 102⟩,
  ⟨726, 640, 6, 10, 84⟩,
  ⟨726, 642, 6, 10, 98⟩,
  ⟨726, 644, 6, 10, 98⟩,
  ⟨726, 656, 6, 10, 100⟩,
  ⟨726, 658, 6, 10, 102⟩,
  ⟨726, 660, 6, 10, 102⟩,
  ⟨726, 704, 4, 10, 88⟩,
  ⟨726, 706, 4, 10, 84⟩,
  ⟨726, 708, 4, 10, 84⟩,
  ⟨726, 720, 4, 10, 92⟩,
  ⟨726, 722, 4, 10, 80⟩,
  ⟨726, 724, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range726Keys : erdos1011PriceS10A5L5Range726Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range726Domain 726 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range726Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range726Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range726 {R J : Nat}
    (hR : 726 ≤ R ∧ R < 727) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range726Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range726Keys erdos1011PriceS10A5L5Range726Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range726
