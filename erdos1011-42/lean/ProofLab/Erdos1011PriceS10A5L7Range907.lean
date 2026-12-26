import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range907Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range907Table : List Erdos1011PriceWitness := [
  ⟨907, 1, 6, 6, 42⟩,
  ⟨907, 2, 6, 4, 42⟩,
  ⟨907, 8, 6, 4, 40⟩,
  ⟨907, 9, 6, 6, 66⟩,
  ⟨907, 10, 6, 6, 66⟩,
  ⟨907, 128, 6, 6, 42⟩,
  ⟨907, 129, 6, 8, 68⟩,
  ⟨907, 130, 6, 6, 68⟩,
  ⟨907, 136, 6, 6, 66⟩,
  ⟨907, 137, 6, 8, 82⟩,
  ⟨907, 138, 6, 8, 82⟩,
  ⟨907, 256, 6, 6, 42⟩,
  ⟨907, 257, 6, 8, 68⟩,
  ⟨907, 258, 6, 6, 68⟩,
  ⟨907, 264, 6, 6, 66⟩,
  ⟨907, 265, 6, 8, 82⟩,
  ⟨907, 266, 6, 8, 82⟩,
  ⟨907, 384, 4, 8, 68⟩,
  ⟨907, 385, 4, 8, 80⟩,
  ⟨907, 386, 4, 8, 80⟩,
  ⟨907, 392, 4, 8, 80⟩,
  ⟨907, 393, 4, 8, 86⟩,
  ⟨907, 394, 4, 8, 88⟩,
  ⟨907, 512, 6, 6, 42⟩,
  ⟨907, 513, 6, 8, 68⟩,
  ⟨907, 514, 6, 6, 68⟩,
  ⟨907, 520, 6, 6, 66⟩,
  ⟨907, 521, 6, 8, 82⟩,
  ⟨907, 522, 6, 8, 82⟩,
  ⟨907, 640, 4, 8, 68⟩,
  ⟨907, 641, 4, 8, 80⟩,
  ⟨907, 642, 4, 8, 80⟩,
  ⟨907, 648, 4, 8, 80⟩,
  ⟨907, 649, 4, 8, 86⟩,
  ⟨907, 650, 4, 8, 88⟩,
  ⟨907, 768, 4, 8, 68⟩,
  ⟨907, 769, 4, 8, 80⟩,
  ⟨907, 770, 4, 8, 80⟩,
  ⟨907, 776, 4, 8, 80⟩,
  ⟨907, 777, 4, 8, 86⟩,
  ⟨907, 778, 4, 8, 88⟩,
  ⟨907, 896, 4, 10, 72⟩,
  ⟨907, 897, 3, 10, 72⟩,
  ⟨907, 898, 3, 10, 75⟩,
  ⟨907, 904, 4, 10, 78⟩,
  ⟨907, 905, 0, 10, 70⟩,
  ⟨907, 906, 2, 10, 74⟩,
  ⟨908, 4, 6, 6, 36⟩,
  ⟨908, 8, 6, 6, 36⟩,
  ⟨908, 128, 6, 6, 36⟩,
  ⟨908, 132, 6, 8, 56⟩,
  ⟨908, 136, 6, 8, 56⟩,
  ⟨908, 256, 6, 6, 36⟩,
  ⟨908, 260, 6, 8, 56⟩,
  ⟨908, 264, 6, 8, 56⟩,
  ⟨908, 384, 6, 8, 56⟩,
  ⟨908, 388, 6, 10, 68⟩,
  ⟨908, 392, 6, 10, 68⟩,
  ⟨908, 512, 6, 6, 36⟩,
  ⟨908, 516, 6, 8, 56⟩,
  ⟨908, 520, 6, 8, 56⟩,
  ⟨908, 640, 6, 8, 56⟩,
  ⟨908, 644, 6, 10, 68⟩,
  ⟨908, 648, 6, 10, 68⟩,
  ⟨908, 768, 6, 8, 56⟩,
  ⟨908, 772, 6, 10, 68⟩,
  ⟨908, 776, 6, 10, 68⟩,
  ⟨908, 896, 4, 10, 66⟩,
  ⟨908, 900, 4, 10, 62⟩,
  ⟨908, 904, 4, 10, 62⟩]

theorem erdos1011PriceS10A5L7Range907Keys : erdos1011PriceS10A5L7Range907Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range907Domain 907 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range907Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range907Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range907 {R J : Nat}
    (hR : 907 ≤ R ∧ R < 909) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range907Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range907Keys erdos1011PriceS10A5L7Range907Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range907
