import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range868Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range868Table : List Erdos1011PriceWitness := [
  ⟨868, 4, 8, 6, 40⟩,
  ⟨868, 32, 8, 8, 40⟩,
  ⟨868, 36, 6, 8, 60⟩,
  ⟨868, 64, 8, 6, 38⟩,
  ⟨868, 68, 6, 6, 64⟩,
  ⟨868, 256, 8, 6, 38⟩,
  ⟨868, 260, 6, 6, 62⟩,
  ⟨868, 288, 6, 8, 62⟩,
  ⟨868, 292, 6, 8, 68⟩,
  ⟨868, 320, 8, 6, 64⟩,
  ⟨868, 324, 6, 8, 72⟩,
  ⟨868, 512, 6, 8, 38⟩,
  ⟨868, 516, 6, 8, 58⟩,
  ⟨868, 544, 6, 8, 58⟩,
  ⟨868, 548, 4, 10, 66⟩,
  ⟨868, 576, 6, 8, 58⟩,
  ⟨868, 580, 6, 8, 68⟩,
  ⟨868, 768, 6, 8, 58⟩,
  ⟨868, 772, 6, 8, 66⟩,
  ⟨868, 800, 6, 8, 68⟩,
  ⟨868, 804, 4, 10, 64⟩,
  ⟨868, 832, 6, 8, 70⟩,
  ⟨868, 836, 6, 10, 68⟩,
  ⟨869, 1, 6, 6, 42⟩,
  ⟨869, 4, 6, 4, 42⟩,
  ⟨869, 5, 6, 6, 68⟩,
  ⟨869, 32, 6, 6, 42⟩,
  ⟨869, 33, 6, 6, 68⟩,
  ⟨869, 36, 6, 6, 66⟩,
  ⟨869, 37, 6, 8, 82⟩,
  ⟨869, 64, 6, 6, 42⟩,
  ⟨869, 65, 6, 6, 66⟩,
  ⟨869, 68, 6, 6, 66⟩,
  ⟨869, 69, 6, 6, 82⟩,
  ⟨869, 256, 6, 6, 42⟩,
  ⟨869, 260, 6, 6, 66⟩,
  ⟨869, 288, 6, 6, 68⟩,
  ⟨869, 292, 6, 6, 80⟩,
  ⟨869, 320, 6, 6, 70⟩,
  ⟨869, 324, 6, 6, 84⟩,
  ⟨869, 512, 6, 8, 40⟩,
  ⟨869, 513, 6, 8, 66⟩,
  ⟨869, 516, 6, 8, 66⟩,
  ⟨869, 517, 4, 8, 80⟩,
  ⟨869, 544, 4, 8, 64⟩,
  ⟨869, 545, 4, 8, 74⟩,
  ⟨869, 548, 4, 8, 74⟩,
  ⟨869, 549, 4, 8, 80⟩,
  ⟨869, 576, 6, 8, 66⟩,
  ⟨869, 577, 4, 8, 76⟩,
  ⟨869, 580, 4, 8, 78⟩,
  ⟨869, 581, 4, 8, 82⟩,
  ⟨869, 768, 6, 8, 66⟩,
  ⟨869, 772, 4, 8, 78⟩,
  ⟨869, 800, 4, 8, 74⟩,
  ⟨869, 804, 4, 8, 76⟩,
  ⟨869, 832, 4, 8, 80⟩,
  ⟨869, 836, 4, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range868Keys : erdos1011PriceS10A5L9Range868Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range868Domain 868 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range868Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range868Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range868 {R J : Nat}
    (hR : 868 ≤ R ∧ R < 870) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range868Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range868Keys erdos1011PriceS10A5L9Range868Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range868
