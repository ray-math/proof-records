import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range760Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range760Table : List Erdos1011PriceWitness := [
  ⟨760, 8, 6, 4, 36⟩,
  ⟨760, 16, 6, 6, 36⟩,
  ⟨760, 32, 6, 6, 36⟩,
  ⟨760, 40, 6, 6, 62⟩,
  ⟨760, 64, 6, 6, 36⟩,
  ⟨760, 72, 6, 6, 62⟩,
  ⟨760, 80, 4, 8, 64⟩,
  ⟨760, 128, 6, 4, 36⟩,
  ⟨760, 136, 6, 6, 60⟩,
  ⟨760, 144, 6, 6, 62⟩,
  ⟨760, 160, 6, 6, 62⟩,
  ⟨760, 168, 4, 8, 78⟩,
  ⟨760, 512, 6, 6, 36⟩,
  ⟨760, 520, 6, 6, 62⟩,
  ⟨760, 528, 4, 8, 64⟩,
  ⟨760, 544, 4, 8, 64⟩,
  ⟨760, 552, 4, 8, 76⟩,
  ⟨760, 576, 4, 8, 64⟩,
  ⟨760, 584, 4, 8, 76⟩,
  ⟨760, 592, 4, 8, 76⟩,
  ⟨760, 640, 6, 6, 62⟩,
  ⟨760, 648, 4, 8, 78⟩,
  ⟨760, 656, 4, 8, 76⟩,
  ⟨760, 672, 4, 8, 76⟩,
  ⟨760, 680, 4, 8, 84⟩,
  ⟨761, 1, 6, 2, 40⟩,
  ⟨761, 8, 6, 4, 42⟩,
  ⟨761, 9, 4, 4, 66⟩,
  ⟨761, 16, 6, 6, 42⟩,
  ⟨761, 17, 4, 6, 66⟩,
  ⟨761, 32, 6, 6, 42⟩,
  ⟨761, 33, 4, 6, 66⟩,
  ⟨761, 40, 4, 6, 66⟩,
  ⟨761, 41, 4, 6, 80⟩,
  ⟨761, 64, 6, 6, 42⟩,
  ⟨761, 65, 4, 6, 66⟩,
  ⟨761, 72, 4, 6, 66⟩,
  ⟨761, 73, 4, 6, 80⟩,
  ⟨761, 80, 4, 6, 66⟩,
  ⟨761, 81, 4, 6, 82⟩,
  ⟨761, 128, 6, 4, 40⟩,
  ⟨761, 129, 4, 4, 68⟩,
  ⟨761, 136, 4, 4, 68⟩,
  ⟨761, 137, 4, 6, 82⟩,
  ⟨761, 144, 4, 6, 66⟩,
  ⟨761, 145, 4, 6, 82⟩,
  ⟨761, 160, 4, 6, 66⟩,
  ⟨761, 161, 4, 6, 82⟩,
  ⟨761, 168, 4, 6, 82⟩,
  ⟨761, 169, 4, 6, 92⟩,
  ⟨761, 512, 6, 6, 42⟩,
  ⟨761, 513, 4, 6, 66⟩,
  ⟨761, 520, 4, 6, 66⟩,
  ⟨761, 521, 4, 6, 80⟩,
  ⟨761, 528, 4, 6, 66⟩,
  ⟨761, 529, 4, 6, 82⟩,
  ⟨761, 544, 4, 6, 66⟩,
  ⟨761, 545, 4, 6, 82⟩,
  ⟨761, 552, 4, 8, 82⟩,
  ⟨761, 553, 4, 8, 90⟩,
  ⟨761, 576, 4, 6, 66⟩,
  ⟨761, 577, 4, 6, 82⟩,
  ⟨761, 584, 4, 8, 82⟩,
  ⟨761, 585, 3, 8, 90⟩,
  ⟨761, 592, 4, 8, 82⟩,
  ⟨761, 593, 3, 8, 92⟩,
  ⟨761, 640, 4, 6, 66⟩,
  ⟨761, 641, 4, 6, 82⟩,
  ⟨761, 648, 4, 6, 82⟩,
  ⟨761, 649, 4, 6, 92⟩,
  ⟨761, 656, 4, 8, 82⟩,
  ⟨761, 657, 4, 8, 92⟩,
  ⟨761, 672, 4, 8, 82⟩,
  ⟨761, 673, 4, 8, 92⟩,
  ⟨761, 680, 4, 8, 92⟩,
  ⟨761, 681, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range760Keys : erdos1011PriceS10A5L9Range760Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range760Domain 760 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range760Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range760Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range760 {R J : Nat}
    (hR : 760 ≤ R ∧ R < 762) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range760Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range760Keys erdos1011PriceS10A5L9Range760Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range760
