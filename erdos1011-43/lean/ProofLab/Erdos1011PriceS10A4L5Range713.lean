import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range713Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range713Table : List Erdos1011PriceWitness := [
  ⟨713, 1, 8, 6, 40⟩,
  ⟨713, 8, 8, 6, 40⟩,
  ⟨713, 9, 8, 8, 64⟩,
  ⟨713, 64, 8, 8, 40⟩,
  ⟨713, 65, 8, 8, 64⟩,
  ⟨713, 72, 8, 8, 64⟩,
  ⟨713, 73, 8, 8, 72⟩,
  ⟨713, 128, 8, 8, 40⟩,
  ⟨713, 129, 8, 8, 64⟩,
  ⟨713, 136, 8, 8, 64⟩,
  ⟨713, 137, 8, 8, 72⟩,
  ⟨713, 192, 8, 8, 64⟩,
  ⟨713, 193, 8, 8, 72⟩,
  ⟨713, 200, 8, 8, 72⟩,
  ⟨713, 201, 8, 8, 64⟩,
  ⟨713, 512, 8, 8, 40⟩,
  ⟨713, 513, 8, 8, 64⟩,
  ⟨713, 520, 8, 8, 64⟩,
  ⟨713, 521, 8, 8, 72⟩,
  ⟨713, 576, 8, 8, 64⟩,
  ⟨713, 577, 8, 8, 72⟩,
  ⟨713, 584, 8, 8, 72⟩,
  ⟨713, 585, 8, 8, 64⟩,
  ⟨713, 640, 8, 8, 64⟩,
  ⟨713, 641, 8, 8, 72⟩,
  ⟨713, 648, 8, 8, 72⟩,
  ⟨713, 649, 8, 8, 64⟩,
  ⟨713, 704, 6, 8, 64⟩,
  ⟨713, 705, 4, 8, 58⟩,
  ⟨713, 712, 4, 8, 58⟩,
  ⟨714, 2, 8, 6, 40⟩,
  ⟨714, 8, 8, 6, 40⟩,
  ⟨714, 10, 8, 8, 64⟩,
  ⟨714, 64, 8, 8, 40⟩,
  ⟨714, 66, 8, 8, 64⟩,
  ⟨714, 72, 8, 8, 64⟩,
  ⟨714, 74, 8, 8, 72⟩,
  ⟨714, 128, 8, 8, 40⟩,
  ⟨714, 130, 8, 8, 64⟩,
  ⟨714, 136, 8, 8, 64⟩,
  ⟨714, 138, 8, 8, 72⟩,
  ⟨714, 192, 8, 8, 64⟩,
  ⟨714, 194, 8, 8, 72⟩,
  ⟨714, 200, 8, 8, 72⟩,
  ⟨714, 202, 8, 8, 64⟩,
  ⟨714, 512, 8, 8, 40⟩,
  ⟨714, 514, 8, 8, 64⟩,
  ⟨714, 520, 8, 8, 64⟩,
  ⟨714, 522, 8, 8, 72⟩,
  ⟨714, 576, 8, 8, 64⟩,
  ⟨714, 578, 8, 8, 72⟩,
  ⟨714, 584, 8, 8, 72⟩,
  ⟨714, 586, 8, 8, 64⟩,
  ⟨714, 640, 8, 8, 64⟩,
  ⟨714, 642, 8, 8, 72⟩,
  ⟨714, 648, 8, 8, 72⟩,
  ⟨714, 650, 8, 8, 64⟩,
  ⟨714, 704, 6, 8, 64⟩,
  ⟨714, 706, 4, 8, 58⟩,
  ⟨714, 712, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range713Keys : erdos1011PriceS10A4L5Range713Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range713Domain 713 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range713Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range713Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range713 {R J : Nat}
    (hR : 713 ≤ R ∧ R < 715) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range713Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range713Keys erdos1011PriceS10A4L5Range713Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range713
