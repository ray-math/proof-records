import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range841Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range841Table : List Erdos1011PriceWitness := [
  ⟨841, 1, 8, 6, 40⟩,
  ⟨841, 8, 8, 6, 40⟩,
  ⟨841, 9, 8, 8, 64⟩,
  ⟨841, 64, 8, 8, 40⟩,
  ⟨841, 65, 8, 8, 64⟩,
  ⟨841, 72, 8, 8, 64⟩,
  ⟨841, 73, 8, 8, 72⟩,
  ⟨841, 256, 8, 8, 40⟩,
  ⟨841, 257, 8, 8, 64⟩,
  ⟨841, 264, 8, 8, 64⟩,
  ⟨841, 265, 8, 8, 72⟩,
  ⟨841, 320, 8, 8, 64⟩,
  ⟨841, 321, 8, 8, 72⟩,
  ⟨841, 328, 8, 8, 72⟩,
  ⟨841, 329, 8, 8, 64⟩,
  ⟨841, 512, 8, 8, 40⟩,
  ⟨841, 513, 8, 8, 64⟩,
  ⟨841, 520, 8, 8, 64⟩,
  ⟨841, 521, 8, 8, 72⟩,
  ⟨841, 576, 8, 8, 64⟩,
  ⟨841, 577, 8, 8, 72⟩,
  ⟨841, 584, 8, 8, 72⟩,
  ⟨841, 585, 8, 8, 64⟩,
  ⟨841, 768, 8, 8, 64⟩,
  ⟨841, 769, 8, 8, 72⟩,
  ⟨841, 776, 8, 8, 72⟩,
  ⟨841, 777, 8, 8, 64⟩,
  ⟨841, 832, 6, 8, 64⟩,
  ⟨841, 833, 4, 8, 58⟩,
  ⟨841, 840, 4, 8, 58⟩,
  ⟨842, 2, 8, 6, 40⟩,
  ⟨842, 8, 8, 6, 40⟩,
  ⟨842, 10, 8, 8, 64⟩,
  ⟨842, 64, 8, 8, 40⟩,
  ⟨842, 66, 8, 8, 64⟩,
  ⟨842, 72, 8, 8, 64⟩,
  ⟨842, 74, 8, 8, 72⟩,
  ⟨842, 256, 8, 8, 40⟩,
  ⟨842, 258, 8, 8, 64⟩,
  ⟨842, 264, 8, 8, 64⟩,
  ⟨842, 266, 8, 8, 72⟩,
  ⟨842, 320, 8, 8, 64⟩,
  ⟨842, 322, 8, 8, 72⟩,
  ⟨842, 328, 8, 8, 72⟩,
  ⟨842, 330, 8, 8, 64⟩,
  ⟨842, 512, 8, 8, 40⟩,
  ⟨842, 514, 8, 8, 64⟩,
  ⟨842, 520, 8, 8, 64⟩,
  ⟨842, 522, 8, 8, 72⟩,
  ⟨842, 576, 8, 8, 64⟩,
  ⟨842, 578, 8, 8, 72⟩,
  ⟨842, 584, 8, 8, 72⟩,
  ⟨842, 586, 8, 8, 64⟩,
  ⟨842, 768, 8, 8, 64⟩,
  ⟨842, 770, 8, 8, 72⟩,
  ⟨842, 776, 8, 8, 72⟩,
  ⟨842, 778, 8, 8, 64⟩,
  ⟨842, 832, 6, 8, 64⟩,
  ⟨842, 834, 4, 8, 58⟩,
  ⟨842, 840, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range841Keys : erdos1011PriceS10A4L5Range841Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range841Domain 841 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range841Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range841Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range841 {R J : Nat}
    (hR : 841 ≤ R ∧ R < 843) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range841Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range841Keys erdos1011PriceS10A4L5Range841Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range841
