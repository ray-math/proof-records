import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range719Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range719Table : List Erdos1011PriceWitness := [
  ⟨719, 1, 6, 6, 42⟩,
  ⟨719, 2, 6, 6, 42⟩,
  ⟨719, 4, 6, 6, 42⟩,
  ⟨719, 5, 4, 6, 72⟩,
  ⟨719, 8, 6, 4, 42⟩,
  ⟨719, 9, 4, 6, 72⟩,
  ⟨719, 10, 4, 6, 72⟩,
  ⟨719, 64, 6, 4, 42⟩,
  ⟨719, 66, 4, 6, 72⟩,
  ⟨719, 68, 4, 6, 72⟩,
  ⟨719, 72, 4, 6, 72⟩,
  ⟨719, 74, 4, 6, 88⟩,
  ⟨719, 128, 6, 6, 42⟩,
  ⟨719, 129, 4, 6, 72⟩,
  ⟨719, 130, 4, 6, 72⟩,
  ⟨719, 132, 4, 6, 72⟩,
  ⟨719, 133, 4, 8, 84⟩,
  ⟨719, 136, 4, 6, 72⟩,
  ⟨719, 137, 4, 8, 86⟩,
  ⟨719, 138, 4, 8, 86⟩,
  ⟨719, 192, 4, 6, 72⟩,
  ⟨719, 194, 4, 8, 86⟩,
  ⟨719, 196, 4, 8, 86⟩,
  ⟨719, 200, 4, 6, 88⟩,
  ⟨719, 202, 4, 8, 92⟩,
  ⟨719, 512, 6, 6, 42⟩,
  ⟨719, 513, 4, 6, 72⟩,
  ⟨719, 514, 4, 6, 72⟩,
  ⟨719, 516, 4, 6, 72⟩,
  ⟨719, 517, 4, 8, 84⟩,
  ⟨719, 520, 4, 6, 72⟩,
  ⟨719, 521, 4, 8, 86⟩,
  ⟨719, 522, 4, 8, 86⟩,
  ⟨719, 576, 4, 6, 72⟩,
  ⟨719, 578, 4, 8, 86⟩,
  ⟨719, 580, 4, 8, 86⟩,
  ⟨719, 584, 4, 6, 88⟩,
  ⟨719, 586, 4, 8, 92⟩,
  ⟨719, 640, 4, 6, 72⟩,
  ⟨719, 641, 4, 8, 84⟩,
  ⟨719, 642, 4, 8, 84⟩,
  ⟨719, 644, 4, 8, 84⟩,
  ⟨719, 645, 4, 8, 88⟩,
  ⟨719, 648, 4, 8, 86⟩,
  ⟨719, 649, 4, 8, 90⟩,
  ⟨719, 650, 4, 8, 90⟩,
  ⟨719, 704, 4, 8, 86⟩,
  ⟨719, 706, 4, 8, 90⟩,
  ⟨719, 708, 4, 8, 90⟩,
  ⟨719, 712, 4, 8, 92⟩,
  ⟨720, 16, 8, 6, 32⟩,
  ⟨720, 64, 8, 6, 32⟩,
  ⟨720, 80, 8, 8, 48⟩,
  ⟨720, 128, 8, 8, 32⟩,
  ⟨720, 144, 8, 8, 48⟩,
  ⟨720, 192, 8, 8, 48⟩,
  ⟨720, 208, 8, 8, 48⟩,
  ⟨720, 512, 8, 8, 32⟩,
  ⟨720, 528, 8, 8, 48⟩,
  ⟨720, 576, 8, 8, 48⟩,
  ⟨720, 592, 8, 8, 48⟩,
  ⟨720, 640, 6, 8, 44⟩,
  ⟨720, 656, 6, 8, 44⟩,
  ⟨720, 704, 6, 8, 44⟩,
  ⟨720, 720, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range719Keys : erdos1011PriceS10A4L7Range719Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range719Domain 719 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range719Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range719Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range719 {R J : Nat}
    (hR : 719 ≤ R ∧ R < 721) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range719Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range719Keys erdos1011PriceS10A4L7Range719Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range719
