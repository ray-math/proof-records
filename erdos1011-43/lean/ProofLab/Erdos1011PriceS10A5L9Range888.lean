import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range888Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range888Table : List Erdos1011PriceWitness := [
  ⟨888, 8, 6, 6, 42⟩,
  ⟨888, 16, 6, 6, 42⟩,
  ⟨888, 32, 6, 6, 42⟩,
  ⟨888, 40, 6, 8, 68⟩,
  ⟨888, 64, 6, 4, 42⟩,
  ⟨888, 72, 6, 6, 66⟩,
  ⟨888, 80, 6, 6, 68⟩,
  ⟨888, 256, 6, 4, 40⟩,
  ⟨888, 264, 6, 6, 66⟩,
  ⟨888, 272, 6, 6, 66⟩,
  ⟨888, 288, 6, 6, 66⟩,
  ⟨888, 296, 6, 8, 82⟩,
  ⟨888, 320, 6, 6, 66⟩,
  ⟨888, 328, 6, 6, 80⟩,
  ⟨888, 336, 6, 8, 82⟩,
  ⟨888, 512, 6, 6, 42⟩,
  ⟨888, 520, 6, 8, 68⟩,
  ⟨888, 528, 4, 8, 68⟩,
  ⟨888, 544, 4, 8, 68⟩,
  ⟨888, 552, 4, 8, 80⟩,
  ⟨888, 576, 6, 6, 68⟩,
  ⟨888, 584, 6, 8, 82⟩,
  ⟨888, 592, 4, 8, 80⟩,
  ⟨888, 768, 6, 6, 66⟩,
  ⟨888, 776, 6, 8, 82⟩,
  ⟨888, 784, 4, 8, 80⟩,
  ⟨888, 800, 4, 8, 80⟩,
  ⟨888, 808, 4, 8, 86⟩,
  ⟨888, 832, 6, 8, 82⟩,
  ⟨888, 840, 6, 8, 86⟩,
  ⟨888, 848, 4, 8, 88⟩,
  ⟨889, 1, 6, 4, 42⟩,
  ⟨889, 8, 6, 4, 42⟩,
  ⟨889, 9, 4, 6, 64⟩,
  ⟨889, 16, 4, 6, 42⟩,
  ⟨889, 17, 4, 6, 64⟩,
  ⟨889, 32, 4, 6, 42⟩,
  ⟨889, 33, 4, 6, 64⟩,
  ⟨889, 40, 4, 6, 64⟩,
  ⟨889, 41, 4, 6, 80⟩,
  ⟨889, 64, 6, 4, 40⟩,
  ⟨889, 65, 4, 4, 66⟩,
  ⟨889, 72, 4, 4, 66⟩,
  ⟨889, 73, 4, 6, 78⟩,
  ⟨889, 80, 4, 6, 64⟩,
  ⟨889, 81, 4, 6, 80⟩,
  ⟨889, 256, 6, 4, 40⟩,
  ⟨889, 264, 4, 4, 66⟩,
  ⟨889, 272, 4, 6, 64⟩,
  ⟨889, 288, 4, 6, 64⟩,
  ⟨889, 296, 4, 6, 80⟩,
  ⟨889, 320, 4, 4, 68⟩,
  ⟨889, 328, 4, 6, 82⟩,
  ⟨889, 336, 4, 6, 82⟩,
  ⟨889, 512, 4, 6, 42⟩,
  ⟨889, 513, 4, 6, 64⟩,
  ⟨889, 520, 4, 6, 64⟩,
  ⟨889, 521, 4, 6, 80⟩,
  ⟨889, 528, 4, 6, 64⟩,
  ⟨889, 529, 4, 8, 80⟩,
  ⟨889, 544, 4, 6, 64⟩,
  ⟨889, 545, 3, 8, 80⟩,
  ⟨889, 552, 4, 8, 80⟩,
  ⟨889, 553, 3, 8, 87⟩,
  ⟨889, 576, 4, 6, 64⟩,
  ⟨889, 577, 4, 6, 80⟩,
  ⟨889, 584, 4, 6, 80⟩,
  ⟨889, 585, 3, 8, 88⟩,
  ⟨889, 592, 4, 8, 80⟩,
  ⟨889, 593, 3, 8, 90⟩,
  ⟨889, 768, 4, 6, 64⟩,
  ⟨889, 776, 4, 6, 80⟩,
  ⟨889, 784, 4, 8, 80⟩,
  ⟨889, 800, 4, 8, 80⟩,
  ⟨889, 808, 3, 8, 90⟩,
  ⟨889, 832, 4, 6, 82⟩,
  ⟨889, 840, 4, 8, 92⟩,
  ⟨889, 848, 4, 8, 92⟩]

theorem erdos1011PriceS10A5L9Range888Keys : erdos1011PriceS10A5L9Range888Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range888Domain 888 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range888Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range888Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range888 {R J : Nat}
    (hR : 888 ≤ R ∧ R < 890) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range888Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range888Keys erdos1011PriceS10A5L9Range888Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range888
