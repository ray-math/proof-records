import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range973Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range973Table : List Erdos1011PriceWitness := [
  ⟨973, 1, 6, 4, 40⟩,
  ⟨973, 4, 6, 4, 40⟩,
  ⟨973, 5, 4, 4, 68⟩,
  ⟨973, 8, 6, 4, 42⟩,
  ⟨973, 9, 4, 4, 66⟩,
  ⟨973, 64, 6, 4, 42⟩,
  ⟨973, 65, 4, 4, 66⟩,
  ⟨973, 68, 4, 4, 66⟩,
  ⟨973, 69, 4, 6, 82⟩,
  ⟨973, 72, 4, 6, 64⟩,
  ⟨973, 73, 4, 6, 78⟩,
  ⟨973, 128, 4, 6, 42⟩,
  ⟨973, 129, 4, 6, 64⟩,
  ⟨973, 132, 4, 6, 64⟩,
  ⟨973, 133, 4, 6, 82⟩,
  ⟨973, 136, 4, 6, 64⟩,
  ⟨973, 137, 4, 6, 80⟩,
  ⟨973, 256, 4, 6, 42⟩,
  ⟨973, 260, 4, 6, 64⟩,
  ⟨973, 264, 4, 6, 64⟩,
  ⟨973, 320, 4, 6, 64⟩,
  ⟨973, 324, 4, 6, 80⟩,
  ⟨973, 328, 4, 6, 80⟩,
  ⟨973, 512, 4, 6, 42⟩,
  ⟨973, 513, 4, 6, 64⟩,
  ⟨973, 516, 4, 6, 64⟩,
  ⟨973, 517, 4, 6, 82⟩,
  ⟨973, 520, 4, 6, 64⟩,
  ⟨973, 521, 4, 6, 80⟩,
  ⟨973, 576, 4, 6, 64⟩,
  ⟨973, 577, 4, 6, 80⟩,
  ⟨973, 580, 4, 6, 80⟩,
  ⟨973, 581, 4, 8, 92⟩,
  ⟨973, 584, 4, 6, 80⟩,
  ⟨973, 585, 3, 8, 88⟩,
  ⟨973, 640, 4, 6, 64⟩,
  ⟨973, 641, 4, 8, 80⟩,
  ⟨973, 644, 4, 8, 80⟩,
  ⟨973, 645, 4, 8, 92⟩,
  ⟨973, 648, 4, 8, 80⟩,
  ⟨973, 649, 3, 8, 90⟩,
  ⟨973, 768, 4, 6, 64⟩,
  ⟨973, 772, 4, 8, 80⟩,
  ⟨973, 776, 3, 8, 80⟩,
  ⟨973, 832, 4, 8, 80⟩,
  ⟨973, 836, 3, 8, 90⟩,
  ⟨973, 840, 3, 8, 87⟩]

theorem erdos1011PriceS10A5L9Range973Keys : erdos1011PriceS10A5L9Range973Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range973Domain 973 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range973Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range973Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range973 {R J : Nat}
    (hR : 973 ≤ R ∧ R < 974) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range973Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range973Keys erdos1011PriceS10A5L9Range973Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range973
