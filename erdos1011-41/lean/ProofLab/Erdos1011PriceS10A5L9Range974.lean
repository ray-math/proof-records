import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range974Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range974Table : List Erdos1011PriceWitness := [
  ⟨974, 2, 6, 4, 40⟩,
  ⟨974, 4, 4, 6, 42⟩,
  ⟨974, 8, 6, 4, 42⟩,
  ⟨974, 10, 4, 4, 66⟩,
  ⟨974, 64, 6, 4, 42⟩,
  ⟨974, 66, 4, 4, 66⟩,
  ⟨974, 68, 4, 6, 64⟩,
  ⟨974, 72, 4, 6, 64⟩,
  ⟨974, 74, 4, 6, 78⟩,
  ⟨974, 128, 4, 6, 42⟩,
  ⟨974, 130, 4, 6, 64⟩,
  ⟨974, 132, 4, 6, 64⟩,
  ⟨974, 136, 4, 6, 64⟩,
  ⟨974, 138, 4, 6, 80⟩,
  ⟨974, 256, 6, 4, 40⟩,
  ⟨974, 258, 4, 4, 68⟩,
  ⟨974, 260, 4, 6, 64⟩,
  ⟨974, 264, 4, 4, 66⟩,
  ⟨974, 266, 4, 6, 82⟩,
  ⟨974, 320, 4, 4, 66⟩,
  ⟨974, 322, 4, 6, 82⟩,
  ⟨974, 324, 4, 6, 80⟩,
  ⟨974, 328, 4, 6, 78⟩,
  ⟨974, 330, 4, 6, 90⟩,
  ⟨974, 512, 4, 6, 42⟩,
  ⟨974, 514, 4, 6, 64⟩,
  ⟨974, 516, 4, 6, 64⟩,
  ⟨974, 520, 4, 6, 64⟩,
  ⟨974, 522, 4, 6, 80⟩,
  ⟨974, 576, 4, 6, 64⟩,
  ⟨974, 578, 4, 6, 80⟩,
  ⟨974, 580, 4, 8, 80⟩,
  ⟨974, 584, 4, 6, 80⟩,
  ⟨974, 586, 4, 8, 88⟩,
  ⟨974, 640, 4, 6, 64⟩,
  ⟨974, 642, 4, 8, 80⟩,
  ⟨974, 644, 3, 8, 78⟩,
  ⟨974, 648, 4, 8, 80⟩,
  ⟨974, 650, 3, 8, 90⟩,
  ⟨974, 768, 4, 6, 64⟩,
  ⟨974, 770, 4, 6, 82⟩,
  ⟨974, 772, 4, 8, 80⟩,
  ⟨974, 776, 4, 6, 80⟩,
  ⟨974, 778, 4, 8, 92⟩,
  ⟨974, 832, 4, 6, 80⟩,
  ⟨974, 834, 4, 8, 92⟩,
  ⟨974, 836, 3, 8, 90⟩,
  ⟨974, 840, 4, 8, 88⟩,
  ⟨974, 842, 4, 8, 94⟩]

theorem erdos1011PriceS10A5L9Range974Keys : erdos1011PriceS10A5L9Range974Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range974Domain 974 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range974Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range974Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range974 {R J : Nat}
    (hR : 974 ≤ R ∧ R < 975) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range974Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range974Keys erdos1011PriceS10A5L9Range974Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range974
