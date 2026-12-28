import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range695Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range695Table : List Erdos1011PriceWitness := [
  ⟨695, 1, 6, 6, 52⟩,
  ⟨695, 2, 6, 6, 52⟩,
  ⟨695, 4, 6, 4, 52⟩,
  ⟨695, 5, 6, 6, 84⟩,
  ⟨695, 16, 6, 4, 52⟩,
  ⟨695, 18, 6, 6, 84⟩,
  ⟨695, 20, 6, 6, 84⟩,
  ⟨695, 32, 6, 6, 52⟩,
  ⟨695, 33, 6, 8, 82⟩,
  ⟨695, 34, 6, 8, 82⟩,
  ⟨695, 36, 6, 6, 84⟩,
  ⟨695, 37, 6, 8, 102⟩,
  ⟨695, 48, 6, 6, 84⟩,
  ⟨695, 50, 6, 8, 102⟩,
  ⟨695, 52, 6, 8, 104⟩,
  ⟨695, 128, 6, 6, 52⟩,
  ⟨695, 129, 6, 8, 82⟩,
  ⟨695, 130, 6, 8, 82⟩,
  ⟨695, 132, 6, 6, 84⟩,
  ⟨695, 133, 6, 8, 102⟩,
  ⟨695, 144, 6, 6, 84⟩,
  ⟨695, 146, 6, 8, 102⟩,
  ⟨695, 148, 6, 8, 104⟩,
  ⟨695, 160, 6, 8, 82⟩,
  ⟨695, 161, 4, 8, 96⟩,
  ⟨695, 162, 4, 8, 96⟩,
  ⟨695, 164, 6, 8, 102⟩,
  ⟨695, 165, 4, 8, 102⟩,
  ⟨695, 176, 6, 8, 102⟩,
  ⟨695, 178, 4, 8, 102⟩,
  ⟨695, 180, 4, 8, 110⟩,
  ⟨695, 512, 6, 6, 52⟩,
  ⟨695, 513, 6, 8, 82⟩,
  ⟨695, 514, 6, 8, 82⟩,
  ⟨695, 516, 6, 6, 84⟩,
  ⟨695, 517, 6, 8, 102⟩,
  ⟨695, 528, 6, 6, 84⟩,
  ⟨695, 530, 6, 8, 102⟩,
  ⟨695, 532, 6, 8, 104⟩,
  ⟨695, 544, 6, 8, 82⟩,
  ⟨695, 545, 4, 8, 96⟩,
  ⟨695, 546, 4, 8, 96⟩,
  ⟨695, 548, 6, 8, 102⟩,
  ⟨695, 549, 4, 8, 102⟩,
  ⟨695, 560, 6, 8, 102⟩,
  ⟨695, 562, 4, 8, 102⟩,
  ⟨695, 564, 4, 8, 110⟩,
  ⟨695, 640, 6, 8, 82⟩,
  ⟨695, 641, 4, 8, 96⟩,
  ⟨695, 642, 4, 8, 96⟩,
  ⟨695, 644, 6, 8, 102⟩,
  ⟨695, 645, 4, 8, 102⟩,
  ⟨695, 656, 6, 8, 102⟩,
  ⟨695, 658, 4, 8, 102⟩,
  ⟨695, 660, 4, 8, 110⟩,
  ⟨695, 672, 4, 8, 96⟩,
  ⟨695, 673, 4, 8, 94⟩,
  ⟨695, 674, 4, 8, 94⟩,
  ⟨695, 676, 4, 8, 102⟩,
  ⟨695, 688, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range695Keys : erdos1011PriceS10A4L5Range695Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range695Domain 695 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range695Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range695Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range695 {R J : Nat}
    (hR : 695 ≤ R ∧ R < 696) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range695Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range695Keys erdos1011PriceS10A4L5Range695Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range695
