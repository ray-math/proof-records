import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range397Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range397Table : List Erdos1011PriceWitness := [
  ⟨397, 1, 8, 6, 38⟩,
  ⟨397, 4, 8, 6, 40⟩,
  ⟨397, 5, 8, 8, 64⟩,
  ⟨397, 8, 8, 8, 40⟩,
  ⟨397, 9, 8, 8, 64⟩,
  ⟨397, 128, 8, 8, 40⟩,
  ⟨397, 129, 8, 8, 64⟩,
  ⟨397, 132, 8, 8, 64⟩,
  ⟨397, 133, 8, 8, 72⟩,
  ⟨397, 136, 6, 8, 64⟩,
  ⟨397, 137, 6, 8, 72⟩,
  ⟨397, 256, 8, 8, 40⟩,
  ⟨397, 257, 8, 8, 64⟩,
  ⟨397, 260, 8, 8, 64⟩,
  ⟨397, 261, 8, 8, 72⟩,
  ⟨397, 264, 6, 8, 64⟩,
  ⟨397, 265, 6, 8, 72⟩,
  ⟨397, 384, 6, 8, 58⟩,
  ⟨397, 385, 6, 8, 66⟩,
  ⟨397, 388, 6, 8, 64⟩,
  ⟨397, 389, 6, 8, 60⟩,
  ⟨397, 392, 6, 8, 62⟩,
  ⟨397, 393, 6, 8, 58⟩,
  ⟨398, 2, 8, 6, 40⟩,
  ⟨398, 4, 8, 8, 40⟩,
  ⟨398, 8, 8, 6, 40⟩,
  ⟨398, 10, 8, 8, 64⟩,
  ⟨398, 128, 8, 8, 40⟩,
  ⟨398, 130, 8, 8, 64⟩,
  ⟨398, 132, 6, 8, 62⟩,
  ⟨398, 136, 8, 8, 64⟩,
  ⟨398, 138, 6, 8, 72⟩,
  ⟨398, 256, 8, 8, 40⟩,
  ⟨398, 258, 8, 8, 64⟩,
  ⟨398, 260, 6, 8, 62⟩,
  ⟨398, 264, 8, 8, 64⟩,
  ⟨398, 266, 6, 8, 72⟩,
  ⟨398, 384, 6, 8, 62⟩,
  ⟨398, 386, 6, 8, 68⟩,
  ⟨398, 388, 6, 8, 64⟩,
  ⟨398, 392, 6, 8, 68⟩,
  ⟨398, 394, 6, 8, 62⟩,
  ⟨399, 1, 6, 6, 44⟩,
  ⟨399, 2, 6, 6, 44⟩,
  ⟨399, 4, 6, 6, 44⟩,
  ⟨399, 5, 6, 8, 70⟩,
  ⟨399, 8, 6, 6, 44⟩,
  ⟨399, 9, 6, 6, 70⟩,
  ⟨399, 10, 6, 8, 70⟩,
  ⟨399, 128, 6, 6, 44⟩,
  ⟨399, 129, 6, 8, 70⟩,
  ⟨399, 130, 6, 8, 68⟩,
  ⟨399, 132, 6, 8, 68⟩,
  ⟨399, 133, 6, 8, 82⟩,
  ⟨399, 136, 6, 8, 70⟩,
  ⟨399, 137, 6, 8, 84⟩,
  ⟨399, 138, 6, 8, 82⟩,
  ⟨399, 256, 6, 6, 44⟩,
  ⟨399, 257, 6, 8, 70⟩,
  ⟨399, 258, 6, 8, 68⟩,
  ⟨399, 260, 6, 8, 68⟩,
  ⟨399, 261, 6, 8, 82⟩,
  ⟨399, 264, 6, 8, 70⟩,
  ⟨399, 265, 6, 8, 84⟩,
  ⟨399, 266, 6, 8, 82⟩,
  ⟨399, 384, 6, 8, 68⟩,
  ⟨399, 385, 6, 8, 82⟩,
  ⟨399, 386, 4, 8, 80⟩,
  ⟨399, 388, 4, 8, 80⟩,
  ⟨399, 389, 4, 8, 80⟩,
  ⟨399, 392, 6, 8, 82⟩,
  ⟨399, 393, 6, 8, 84⟩,
  ⟨399, 394, 4, 8, 80⟩,
  ⟨400, 16, 8, 8, 24⟩,
  ⟨400, 128, 8, 8, 24⟩,
  ⟨400, 144, 8, 8, 32⟩,
  ⟨400, 256, 8, 8, 24⟩,
  ⟨400, 272, 8, 8, 32⟩,
  ⟨400, 384, 8, 8, 32⟩,
  ⟨400, 400, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range397Keys : erdos1011PriceS10A4L7Range397Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range397Domain 397 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range397Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range397Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range397 {R J : Nat}
    (hR : 397 ≤ R ∧ R < 401) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range397Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range397Keys erdos1011PriceS10A4L7Range397Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range397
