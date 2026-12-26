import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range726Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range726Table : List Erdos1011PriceWitness := [
  ⟨726, 2, 6, 6, 44⟩,
  ⟨726, 4, 6, 6, 44⟩,
  ⟨726, 16, 6, 4, 42⟩,
  ⟨726, 18, 6, 6, 68⟩,
  ⟨726, 20, 6, 6, 68⟩,
  ⟨726, 64, 6, 6, 44⟩,
  ⟨726, 66, 6, 6, 70⟩,
  ⟨726, 68, 6, 6, 68⟩,
  ⟨726, 80, 6, 6, 68⟩,
  ⟨726, 82, 6, 6, 84⟩,
  ⟨726, 84, 6, 6, 84⟩,
  ⟨726, 128, 6, 6, 44⟩,
  ⟨726, 130, 6, 8, 68⟩,
  ⟨726, 132, 6, 6, 70⟩,
  ⟨726, 144, 6, 6, 68⟩,
  ⟨726, 146, 6, 6, 82⟩,
  ⟨726, 148, 6, 6, 84⟩,
  ⟨726, 512, 6, 8, 42⟩,
  ⟨726, 514, 4, 8, 68⟩,
  ⟨726, 516, 6, 8, 68⟩,
  ⟨726, 528, 6, 6, 68⟩,
  ⟨726, 530, 4, 8, 80⟩,
  ⟨726, 532, 6, 8, 82⟩,
  ⟨726, 576, 6, 8, 68⟩,
  ⟨726, 578, 4, 8, 78⟩,
  ⟨726, 580, 4, 8, 80⟩,
  ⟨726, 592, 6, 8, 82⟩,
  ⟨726, 594, 4, 8, 84⟩,
  ⟨726, 596, 4, 8, 88⟩,
  ⟨726, 640, 4, 8, 68⟩,
  ⟨726, 642, 4, 8, 74⟩,
  ⟨726, 644, 4, 8, 78⟩,
  ⟨726, 656, 4, 8, 80⟩,
  ⟨726, 658, 4, 8, 78⟩,
  ⟨726, 660, 4, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range726Keys : erdos1011PriceS10A5L9Range726Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range726Domain 726 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range726Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range726Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range726 {R J : Nat}
    (hR : 726 ≤ R ∧ R < 727) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range726Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range726Keys erdos1011PriceS10A5L9Range726Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range726
