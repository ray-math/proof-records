import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range728Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range728Table : List Erdos1011PriceWitness := [
  ⟨728, 8, 8, 8, 40⟩,
  ⟨728, 16, 8, 8, 40⟩,
  ⟨728, 64, 8, 8, 40⟩,
  ⟨728, 72, 8, 8, 64⟩,
  ⟨728, 80, 8, 8, 64⟩,
  ⟨728, 128, 8, 8, 40⟩,
  ⟨728, 136, 8, 8, 64⟩,
  ⟨728, 144, 8, 8, 64⟩,
  ⟨728, 192, 8, 8, 64⟩,
  ⟨728, 200, 8, 8, 72⟩,
  ⟨728, 208, 8, 8, 72⟩,
  ⟨728, 512, 8, 8, 40⟩,
  ⟨728, 520, 8, 8, 64⟩,
  ⟨728, 528, 8, 8, 64⟩,
  ⟨728, 576, 8, 8, 64⟩,
  ⟨728, 584, 8, 8, 72⟩,
  ⟨728, 592, 8, 8, 72⟩,
  ⟨728, 640, 8, 8, 64⟩,
  ⟨728, 648, 8, 8, 72⟩,
  ⟨728, 656, 8, 8, 72⟩,
  ⟨728, 704, 6, 8, 68⟩,
  ⟨728, 712, 6, 8, 60⟩,
  ⟨728, 720, 6, 8, 60⟩,
  ⟨729, 1, 8, 6, 48⟩,
  ⟨729, 8, 8, 6, 48⟩,
  ⟨729, 9, 6, 8, 80⟩,
  ⟨729, 16, 8, 8, 48⟩,
  ⟨729, 64, 8, 8, 48⟩,
  ⟨729, 65, 6, 8, 78⟩,
  ⟨729, 72, 6, 8, 78⟩,
  ⟨729, 73, 6, 8, 90⟩,
  ⟨729, 80, 6, 8, 76⟩,
  ⟨729, 128, 8, 8, 48⟩,
  ⟨729, 129, 6, 8, 78⟩,
  ⟨729, 136, 6, 8, 78⟩,
  ⟨729, 137, 6, 8, 90⟩,
  ⟨729, 144, 6, 8, 76⟩,
  ⟨729, 192, 6, 8, 76⟩,
  ⟨729, 193, 6, 8, 88⟩,
  ⟨729, 200, 6, 8, 88⟩,
  ⟨729, 201, 6, 8, 88⟩,
  ⟨729, 208, 6, 8, 86⟩,
  ⟨729, 512, 8, 8, 48⟩,
  ⟨729, 513, 6, 8, 78⟩,
  ⟨729, 520, 6, 8, 78⟩,
  ⟨729, 521, 6, 8, 90⟩,
  ⟨729, 528, 6, 8, 76⟩,
  ⟨729, 576, 6, 8, 76⟩,
  ⟨729, 577, 6, 8, 88⟩,
  ⟨729, 584, 6, 8, 88⟩,
  ⟨729, 585, 6, 8, 88⟩,
  ⟨729, 592, 6, 8, 86⟩,
  ⟨729, 640, 6, 8, 76⟩,
  ⟨729, 641, 6, 8, 88⟩,
  ⟨729, 648, 6, 8, 88⟩,
  ⟨729, 649, 6, 8, 88⟩,
  ⟨729, 656, 6, 8, 86⟩,
  ⟨729, 704, 6, 8, 86⟩,
  ⟨729, 705, 6, 8, 86⟩,
  ⟨729, 712, 6, 8, 86⟩,
  ⟨729, 720, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range728Keys : erdos1011PriceS10A4L5Range728Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range728Domain 728 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range728Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range728Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range728 {R J : Nat}
    (hR : 728 ≤ R ∧ R < 730) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range728Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range728Keys erdos1011PriceS10A4L5Range728Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range728
