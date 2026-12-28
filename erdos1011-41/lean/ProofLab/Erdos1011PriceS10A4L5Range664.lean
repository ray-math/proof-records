import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range664Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range664Table : List Erdos1011PriceWitness := [
  ⟨664, 8, 8, 8, 32⟩,
  ⟨664, 16, 8, 8, 32⟩,
  ⟨664, 128, 8, 8, 32⟩,
  ⟨664, 136, 8, 8, 48⟩,
  ⟨664, 144, 8, 8, 48⟩,
  ⟨664, 512, 8, 8, 32⟩,
  ⟨664, 520, 8, 8, 48⟩,
  ⟨664, 528, 8, 8, 48⟩,
  ⟨664, 640, 8, 8, 48⟩,
  ⟨664, 648, 8, 8, 48⟩,
  ⟨664, 656, 8, 8, 48⟩,
  ⟨665, 1, 8, 8, 40⟩,
  ⟨665, 8, 8, 8, 40⟩,
  ⟨665, 9, 8, 8, 64⟩,
  ⟨665, 16, 8, 8, 40⟩,
  ⟨665, 128, 8, 8, 40⟩,
  ⟨665, 129, 8, 8, 64⟩,
  ⟨665, 136, 8, 8, 64⟩,
  ⟨665, 137, 8, 8, 72⟩,
  ⟨665, 144, 8, 8, 64⟩,
  ⟨665, 512, 8, 8, 40⟩,
  ⟨665, 513, 8, 8, 64⟩,
  ⟨665, 520, 8, 8, 64⟩,
  ⟨665, 521, 8, 8, 72⟩,
  ⟨665, 528, 8, 8, 64⟩,
  ⟨665, 640, 8, 8, 64⟩,
  ⟨665, 641, 8, 8, 72⟩,
  ⟨665, 648, 8, 8, 72⟩,
  ⟨665, 649, 8, 8, 64⟩,
  ⟨665, 656, 8, 8, 72⟩,
  ⟨666, 2, 8, 6, 40⟩,
  ⟨666, 8, 8, 8, 40⟩,
  ⟨666, 10, 8, 8, 64⟩,
  ⟨666, 16, 8, 8, 40⟩,
  ⟨666, 18, 8, 8, 64⟩,
  ⟨666, 128, 8, 8, 40⟩,
  ⟨666, 130, 8, 8, 64⟩,
  ⟨666, 136, 8, 8, 64⟩,
  ⟨666, 138, 8, 8, 72⟩,
  ⟨666, 144, 8, 8, 64⟩,
  ⟨666, 146, 8, 8, 72⟩,
  ⟨666, 512, 8, 8, 40⟩,
  ⟨666, 514, 8, 8, 64⟩,
  ⟨666, 520, 8, 8, 64⟩,
  ⟨666, 522, 8, 8, 72⟩,
  ⟨666, 528, 8, 8, 64⟩,
  ⟨666, 530, 8, 8, 72⟩,
  ⟨666, 640, 8, 8, 64⟩,
  ⟨666, 642, 8, 8, 72⟩,
  ⟨666, 648, 6, 8, 70⟩,
  ⟨666, 650, 6, 8, 64⟩,
  ⟨666, 656, 6, 8, 70⟩,
  ⟨666, 658, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range664Keys : erdos1011PriceS10A4L5Range664Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range664Domain 664 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range664Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range664Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range664 {R J : Nat}
    (hR : 664 ≤ R ∧ R < 667) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range664Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range664Keys erdos1011PriceS10A4L5Range664Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range664
