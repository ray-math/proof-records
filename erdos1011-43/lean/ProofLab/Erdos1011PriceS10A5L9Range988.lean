import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range988Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range988Table : List Erdos1011PriceWitness := [
  ⟨988, 4, 6, 4, 42⟩,
  ⟨988, 8, 4, 6, 42⟩,
  ⟨988, 16, 6, 4, 40⟩,
  ⟨988, 20, 4, 4, 66⟩,
  ⟨988, 64, 6, 4, 40⟩,
  ⟨988, 68, 4, 4, 66⟩,
  ⟨988, 72, 4, 6, 64⟩,
  ⟨988, 80, 4, 4, 68⟩,
  ⟨988, 84, 4, 6, 82⟩,
  ⟨988, 128, 4, 6, 42⟩,
  ⟨988, 132, 4, 6, 64⟩,
  ⟨988, 136, 4, 6, 64⟩,
  ⟨988, 144, 4, 6, 64⟩,
  ⟨988, 148, 4, 6, 80⟩,
  ⟨988, 256, 6, 4, 42⟩,
  ⟨988, 260, 4, 6, 64⟩,
  ⟨988, 264, 4, 6, 64⟩,
  ⟨988, 272, 4, 4, 66⟩,
  ⟨988, 276, 4, 6, 78⟩,
  ⟨988, 320, 4, 4, 66⟩,
  ⟨988, 324, 4, 6, 78⟩,
  ⟨988, 328, 4, 6, 80⟩,
  ⟨988, 336, 4, 6, 82⟩,
  ⟨988, 340, 4, 6, 90⟩,
  ⟨988, 512, 4, 6, 42⟩,
  ⟨988, 516, 4, 6, 64⟩,
  ⟨988, 520, 4, 6, 64⟩,
  ⟨988, 528, 4, 6, 64⟩,
  ⟨988, 532, 4, 6, 80⟩,
  ⟨988, 576, 4, 6, 64⟩,
  ⟨988, 580, 4, 6, 80⟩,
  ⟨988, 584, 4, 8, 80⟩,
  ⟨988, 592, 4, 6, 82⟩,
  ⟨988, 596, 4, 8, 92⟩,
  ⟨988, 640, 4, 6, 64⟩,
  ⟨988, 644, 4, 8, 80⟩,
  ⟨988, 648, 3, 8, 78⟩,
  ⟨988, 656, 4, 8, 80⟩,
  ⟨988, 660, 3, 8, 90⟩,
  ⟨988, 768, 4, 6, 64⟩,
  ⟨988, 772, 4, 6, 80⟩,
  ⟨988, 776, 4, 8, 80⟩,
  ⟨988, 784, 4, 6, 80⟩,
  ⟨988, 788, 4, 8, 88⟩,
  ⟨988, 832, 4, 6, 80⟩,
  ⟨988, 836, 4, 8, 88⟩,
  ⟨988, 840, 3, 8, 90⟩,
  ⟨988, 848, 4, 8, 92⟩,
  ⟨988, 852, 4, 8, 94⟩]

theorem erdos1011PriceS10A5L9Range988Keys : erdos1011PriceS10A5L9Range988Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range988Domain 988 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range988Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range988Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range988 {R J : Nat}
    (hR : 988 ≤ R ∧ R < 989) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range988Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range988Keys erdos1011PriceS10A5L9Range988Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range988
