import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range901Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range901Table : List Erdos1011PriceWitness := [
  ⟨901, 1, 8, 4, 38⟩,
  ⟨901, 4, 8, 4, 38⟩,
  ⟨901, 5, 8, 6, 60⟩,
  ⟨901, 128, 8, 8, 40⟩,
  ⟨901, 129, 6, 8, 64⟩,
  ⟨901, 132, 6, 8, 64⟩,
  ⟨901, 133, 6, 8, 72⟩,
  ⟨901, 256, 8, 8, 40⟩,
  ⟨901, 257, 6, 8, 64⟩,
  ⟨901, 260, 6, 8, 64⟩,
  ⟨901, 261, 6, 8, 72⟩,
  ⟨901, 384, 6, 10, 62⟩,
  ⟨901, 385, 6, 10, 72⟩,
  ⟨901, 388, 6, 10, 72⟩,
  ⟨901, 389, 6, 10, 70⟩,
  ⟨901, 512, 8, 8, 40⟩,
  ⟨901, 513, 6, 8, 64⟩,
  ⟨901, 516, 6, 8, 64⟩,
  ⟨901, 517, 6, 8, 72⟩,
  ⟨901, 640, 6, 10, 62⟩,
  ⟨901, 641, 6, 10, 72⟩,
  ⟨901, 644, 6, 10, 72⟩,
  ⟨901, 645, 6, 10, 70⟩,
  ⟨901, 768, 6, 10, 62⟩,
  ⟨901, 769, 6, 10, 72⟩,
  ⟨901, 772, 6, 10, 72⟩,
  ⟨901, 773, 6, 10, 70⟩,
  ⟨901, 896, 4, 10, 58⟩,
  ⟨901, 897, 2, 10, 58⟩,
  ⟨901, 900, 2, 10, 58⟩,
  ⟨901, 901, 0, 10, 50⟩,
  ⟨902, 2, 6, 6, 36⟩,
  ⟨902, 4, 6, 6, 36⟩,
  ⟨902, 128, 6, 6, 36⟩,
  ⟨902, 130, 6, 8, 56⟩,
  ⟨902, 132, 6, 8, 56⟩,
  ⟨902, 256, 6, 6, 36⟩,
  ⟨902, 258, 6, 8, 56⟩,
  ⟨902, 260, 6, 8, 56⟩,
  ⟨902, 384, 6, 8, 56⟩,
  ⟨902, 386, 6, 10, 68⟩,
  ⟨902, 388, 6, 10, 68⟩,
  ⟨902, 512, 6, 6, 36⟩,
  ⟨902, 514, 6, 8, 56⟩,
  ⟨902, 516, 6, 8, 56⟩,
  ⟨902, 640, 6, 8, 56⟩,
  ⟨902, 642, 6, 10, 68⟩,
  ⟨902, 644, 6, 10, 68⟩,
  ⟨902, 768, 6, 8, 56⟩,
  ⟨902, 770, 6, 10, 68⟩,
  ⟨902, 772, 6, 10, 68⟩,
  ⟨902, 896, 4, 10, 66⟩,
  ⟨902, 898, 4, 10, 62⟩,
  ⟨902, 900, 4, 10, 62⟩]

theorem erdos1011PriceS10A5L7Range901Keys : erdos1011PriceS10A5L7Range901Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range901Domain 901 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range901Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range901Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range901 {R J : Nat}
    (hR : 901 ≤ R ∧ R < 903) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range901Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range901Keys erdos1011PriceS10A5L7Range901Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range901
