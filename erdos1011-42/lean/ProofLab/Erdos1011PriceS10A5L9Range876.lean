import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range876Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range876Table : List Erdos1011PriceWitness := [
  ⟨876, 4, 6, 6, 42⟩,
  ⟨876, 8, 6, 6, 42⟩,
  ⟨876, 32, 6, 6, 42⟩,
  ⟨876, 36, 6, 6, 68⟩,
  ⟨876, 40, 6, 6, 70⟩,
  ⟨876, 64, 6, 6, 42⟩,
  ⟨876, 68, 6, 6, 68⟩,
  ⟨876, 72, 6, 6, 66⟩,
  ⟨876, 256, 6, 4, 42⟩,
  ⟨876, 260, 6, 6, 66⟩,
  ⟨876, 264, 6, 6, 66⟩,
  ⟨876, 288, 6, 6, 66⟩,
  ⟨876, 292, 6, 6, 80⟩,
  ⟨876, 296, 6, 6, 84⟩,
  ⟨876, 320, 6, 6, 68⟩,
  ⟨876, 324, 6, 8, 82⟩,
  ⟨876, 328, 6, 6, 82⟩,
  ⟨876, 512, 6, 8, 40⟩,
  ⟨876, 516, 4, 8, 64⟩,
  ⟨876, 520, 6, 8, 66⟩,
  ⟨876, 544, 6, 8, 66⟩,
  ⟨876, 548, 4, 8, 74⟩,
  ⟨876, 552, 4, 8, 80⟩,
  ⟨876, 576, 6, 8, 66⟩,
  ⟨876, 580, 4, 8, 74⟩,
  ⟨876, 584, 4, 8, 76⟩,
  ⟨876, 768, 6, 8, 66⟩,
  ⟨876, 772, 4, 8, 74⟩,
  ⟨876, 776, 4, 8, 78⟩,
  ⟨876, 800, 4, 8, 78⟩,
  ⟨876, 804, 4, 8, 76⟩,
  ⟨876, 808, 4, 8, 84⟩,
  ⟨876, 832, 4, 8, 80⟩,
  ⟨876, 836, 4, 8, 80⟩,
  ⟨876, 840, 4, 8, 82⟩]

theorem erdos1011PriceS10A5L9Range876Keys : erdos1011PriceS10A5L9Range876Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range876Domain 876 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range876Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range876Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range876 {R J : Nat}
    (hR : 876 ≤ R ∧ R < 877) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range876Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range876Keys erdos1011PriceS10A5L9Range876Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range876
