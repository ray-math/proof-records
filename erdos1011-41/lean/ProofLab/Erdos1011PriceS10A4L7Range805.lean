import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range805Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range805Table : List Erdos1011PriceWitness := [
  ⟨805, 1, 8, 6, 38⟩,
  ⟨805, 4, 8, 6, 40⟩,
  ⟨805, 5, 8, 6, 64⟩,
  ⟨805, 32, 8, 6, 40⟩,
  ⟨805, 33, 8, 6, 64⟩,
  ⟨805, 36, 8, 6, 64⟩,
  ⟨805, 37, 8, 8, 72⟩,
  ⟨805, 256, 8, 8, 40⟩,
  ⟨805, 257, 8, 8, 64⟩,
  ⟨805, 260, 8, 8, 64⟩,
  ⟨805, 261, 8, 8, 72⟩,
  ⟨805, 288, 8, 8, 64⟩,
  ⟨805, 289, 8, 8, 72⟩,
  ⟨805, 292, 8, 8, 72⟩,
  ⟨805, 293, 8, 8, 64⟩,
  ⟨805, 512, 8, 8, 40⟩,
  ⟨805, 513, 8, 8, 64⟩,
  ⟨805, 516, 8, 8, 64⟩,
  ⟨805, 517, 8, 8, 72⟩,
  ⟨805, 544, 8, 8, 64⟩,
  ⟨805, 545, 8, 8, 72⟩,
  ⟨805, 548, 8, 8, 72⟩,
  ⟨805, 549, 8, 8, 64⟩,
  ⟨805, 768, 6, 8, 56⟩,
  ⟨805, 769, 6, 8, 64⟩,
  ⟨805, 772, 4, 8, 62⟩,
  ⟨805, 773, 4, 8, 58⟩,
  ⟨805, 800, 4, 8, 62⟩,
  ⟨805, 801, 4, 8, 58⟩,
  ⟨805, 804, 4, 8, 52⟩,
  ⟨806, 2, 8, 8, 40⟩,
  ⟨806, 4, 8, 8, 40⟩,
  ⟨806, 32, 8, 6, 40⟩,
  ⟨806, 34, 8, 8, 64⟩,
  ⟨806, 36, 8, 8, 64⟩,
  ⟨806, 256, 8, 8, 40⟩,
  ⟨806, 258, 8, 8, 64⟩,
  ⟨806, 260, 8, 8, 64⟩,
  ⟨806, 288, 8, 8, 64⟩,
  ⟨806, 290, 6, 8, 72⟩,
  ⟨806, 292, 6, 8, 72⟩,
  ⟨806, 512, 8, 8, 40⟩,
  ⟨806, 514, 8, 8, 64⟩,
  ⟨806, 516, 8, 8, 64⟩,
  ⟨806, 544, 8, 8, 64⟩,
  ⟨806, 546, 6, 8, 72⟩,
  ⟨806, 548, 6, 8, 72⟩,
  ⟨806, 768, 6, 8, 62⟩,
  ⟨806, 770, 6, 8, 66⟩,
  ⟨806, 772, 6, 8, 66⟩,
  ⟨806, 800, 6, 8, 68⟩,
  ⟨806, 802, 6, 8, 60⟩,
  ⟨806, 804, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range805Keys : erdos1011PriceS10A4L7Range805Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range805Domain 805 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range805Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range805Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range805 {R J : Nat}
    (hR : 805 ≤ R ∧ R < 807) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range805Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range805Keys erdos1011PriceS10A4L7Range805Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range805
