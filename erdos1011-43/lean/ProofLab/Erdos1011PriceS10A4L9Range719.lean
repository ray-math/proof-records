import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range719Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range719Table : List Erdos1011PriceWitness := [
  ⟨719, 1, 6, 4, 40⟩,
  ⟨719, 2, 4, 6, 42⟩,
  ⟨719, 4, 4, 6, 42⟩,
  ⟨719, 5, 4, 6, 64⟩,
  ⟨719, 8, 6, 4, 42⟩,
  ⟨719, 9, 4, 4, 66⟩,
  ⟨719, 10, 4, 6, 64⟩,
  ⟨719, 64, 6, 4, 42⟩,
  ⟨719, 65, 4, 4, 66⟩,
  ⟨719, 66, 4, 6, 64⟩,
  ⟨719, 68, 4, 6, 64⟩,
  ⟨719, 69, 4, 6, 80⟩,
  ⟨719, 72, 4, 6, 64⟩,
  ⟨719, 73, 4, 6, 78⟩,
  ⟨719, 74, 4, 6, 80⟩,
  ⟨719, 128, 6, 4, 40⟩,
  ⟨719, 129, 4, 4, 68⟩,
  ⟨719, 130, 4, 6, 64⟩,
  ⟨719, 132, 4, 6, 64⟩,
  ⟨719, 133, 4, 6, 82⟩,
  ⟨719, 136, 4, 4, 66⟩,
  ⟨719, 137, 4, 6, 82⟩,
  ⟨719, 138, 4, 6, 80⟩,
  ⟨719, 512, 4, 6, 42⟩,
  ⟨719, 513, 4, 6, 64⟩,
  ⟨719, 514, 4, 6, 64⟩,
  ⟨719, 516, 4, 6, 64⟩,
  ⟨719, 517, 4, 8, 80⟩,
  ⟨719, 520, 4, 6, 64⟩,
  ⟨719, 521, 4, 6, 80⟩,
  ⟨719, 522, 4, 8, 78⟩,
  ⟨719, 576, 4, 6, 64⟩,
  ⟨719, 577, 4, 6, 80⟩,
  ⟨719, 578, 3, 8, 78⟩,
  ⟨719, 580, 4, 8, 78⟩,
  ⟨719, 581, 3, 8, 86⟩,
  ⟨719, 584, 4, 6, 80⟩,
  ⟨719, 585, 3, 8, 88⟩,
  ⟨719, 586, 3, 8, 81⟩,
  ⟨719, 640, 4, 6, 64⟩,
  ⟨719, 641, 4, 6, 82⟩,
  ⟨719, 642, 4, 8, 80⟩,
  ⟨719, 644, 4, 8, 80⟩,
  ⟨719, 645, 4, 8, 88⟩,
  ⟨719, 648, 4, 6, 80⟩,
  ⟨719, 649, 4, 8, 90⟩,
  ⟨719, 650, 3, 8, 86⟩,
  ⟨720, 16, 8, 6, 30⟩,
  ⟨720, 64, 8, 6, 32⟩,
  ⟨720, 80, 8, 8, 48⟩,
  ⟨720, 128, 8, 8, 32⟩,
  ⟨720, 144, 8, 8, 48⟩,
  ⟨720, 512, 8, 8, 32⟩,
  ⟨720, 528, 6, 8, 48⟩,
  ⟨720, 576, 6, 8, 46⟩,
  ⟨720, 592, 6, 8, 48⟩,
  ⟨720, 640, 6, 8, 42⟩,
  ⟨720, 656, 6, 8, 44⟩]

theorem erdos1011PriceS10A4L9Range719Keys : erdos1011PriceS10A4L9Range719Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range719Domain 719 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range719Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range719Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range719 {R J : Nat}
    (hR : 719 ≤ R ∧ R < 721) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range719Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range719Keys erdos1011PriceS10A4L9Range719Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range719
