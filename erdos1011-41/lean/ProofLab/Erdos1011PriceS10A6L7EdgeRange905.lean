import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange905Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange905Table : List Erdos1011PriceWitness := [
  ⟨905, 1, 8, 6, 38⟩,
  ⟨905, 8, 8, 6, 38⟩,
  ⟨905, 9, 6, 6, 60⟩,
  ⟨905, 128, 6, 8, 40⟩,
  ⟨905, 129, 6, 8, 60⟩,
  ⟨905, 136, 6, 8, 60⟩,
  ⟨905, 137, 6, 8, 68⟩,
  ⟨905, 256, 6, 8, 40⟩,
  ⟨905, 257, 6, 8, 60⟩,
  ⟨905, 264, 6, 8, 60⟩,
  ⟨905, 265, 6, 8, 68⟩,
  ⟨905, 384, 6, 8, 60⟩,
  ⟨905, 385, 6, 10, 70⟩,
  ⟨905, 392, 6, 10, 70⟩,
  ⟨905, 393, 6, 10, 68⟩,
  ⟨905, 512, 6, 8, 40⟩,
  ⟨905, 513, 6, 8, 60⟩,
  ⟨905, 520, 6, 8, 60⟩,
  ⟨905, 521, 6, 8, 68⟩,
  ⟨905, 640, 6, 8, 60⟩,
  ⟨905, 641, 6, 10, 70⟩,
  ⟨905, 648, 6, 10, 70⟩,
  ⟨905, 649, 6, 10, 68⟩,
  ⟨905, 768, 6, 8, 60⟩,
  ⟨905, 769, 6, 10, 70⟩,
  ⟨905, 776, 6, 10, 70⟩,
  ⟨905, 777, 6, 10, 68⟩,
  ⟨905, 896, 4, 10, 66⟩,
  ⟨905, 897, 4, 10, 68⟩,
  ⟨905, 904, 4, 10, 68⟩,
  ⟨905, 905, 0, 12, 60⟩,
  ⟨906, 2, 8, 4, 38⟩,
  ⟨906, 8, 8, 4, 38⟩,
  ⟨906, 10, 8, 6, 60⟩,
  ⟨906, 128, 8, 8, 40⟩,
  ⟨906, 130, 6, 8, 64⟩,
  ⟨906, 136, 6, 8, 64⟩,
  ⟨906, 138, 6, 8, 72⟩,
  ⟨906, 256, 8, 8, 40⟩,
  ⟨906, 258, 6, 8, 64⟩,
  ⟨906, 264, 6, 8, 64⟩,
  ⟨906, 266, 6, 8, 72⟩,
  ⟨906, 384, 6, 10, 62⟩,
  ⟨906, 386, 6, 10, 72⟩,
  ⟨906, 392, 6, 10, 72⟩,
  ⟨906, 394, 6, 10, 70⟩,
  ⟨906, 512, 8, 8, 40⟩,
  ⟨906, 514, 6, 8, 64⟩,
  ⟨906, 520, 6, 8, 64⟩,
  ⟨906, 522, 6, 8, 72⟩,
  ⟨906, 640, 6, 10, 62⟩,
  ⟨906, 642, 6, 10, 72⟩,
  ⟨906, 648, 6, 10, 72⟩,
  ⟨906, 650, 6, 10, 70⟩,
  ⟨906, 768, 6, 10, 62⟩,
  ⟨906, 770, 6, 10, 72⟩,
  ⟨906, 776, 6, 10, 72⟩,
  ⟨906, 778, 6, 10, 70⟩,
  ⟨906, 896, 4, 10, 64⟩,
  ⟨906, 898, 2, 10, 66⟩,
  ⟨906, 904, 2, 10, 66⟩,
  ⟨906, 906, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange905Keys : erdos1011PriceS10A6L7EdgeRange905Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange905Domain 905 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange905Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange905Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange905 {R J : Nat}
    (hR : 905 ≤ R ∧ R < 907) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange905Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange905Keys erdos1011PriceS10A6L7EdgeRange905Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange905
