import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range275Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range275Table : List Erdos1011PriceWitness := [
  ⟨275, 1, 8, 10, 36⟩,
  ⟨275, 2, 8, 8, 38⟩,
  ⟨275, 16, 8, 8, 38⟩,
  ⟨275, 17, 8, 10, 54⟩,
  ⟨275, 18, 8, 8, 54⟩,
  ⟨275, 256, 8, 8, 38⟩,
  ⟨275, 258, 8, 10, 56⟩,
  ⟨275, 272, 8, 8, 56⟩,
  ⟨275, 274, 8, 10, 58⟩,
  ⟨276, 4, 8, 8, 30⟩,
  ⟨276, 16, 10, 8, 28⟩,
  ⟨276, 20, 8, 10, 40⟩,
  ⟨276, 256, 8, 10, 28⟩,
  ⟨276, 260, 8, 10, 36⟩,
  ⟨276, 272, 8, 10, 38⟩,
  ⟨276, 276, 0, 10, 30⟩,
  ⟨277, 1, 8, 8, 38⟩,
  ⟨277, 4, 8, 6, 38⟩,
  ⟨277, 5, 8, 8, 56⟩,
  ⟨277, 16, 8, 8, 38⟩,
  ⟨277, 17, 8, 8, 54⟩,
  ⟨277, 20, 8, 8, 54⟩,
  ⟨277, 21, 8, 10, 58⟩,
  ⟨277, 256, 8, 10, 36⟩,
  ⟨277, 260, 8, 8, 54⟩,
  ⟨277, 272, 8, 10, 54⟩,
  ⟨277, 276, 8, 10, 56⟩,
  ⟨278, 2, 8, 8, 36⟩,
  ⟨278, 4, 8, 8, 36⟩,
  ⟨278, 16, 8, 8, 36⟩,
  ⟨278, 18, 8, 8, 52⟩,
  ⟨278, 20, 8, 10, 54⟩,
  ⟨278, 256, 8, 8, 36⟩,
  ⟨278, 258, 8, 10, 54⟩,
  ⟨278, 260, 8, 8, 52⟩,
  ⟨278, 272, 8, 8, 52⟩,
  ⟨278, 274, 8, 10, 56⟩,
  ⟨278, 276, 8, 10, 56⟩,
  ⟨279, 1, 8, 8, 44⟩,
  ⟨279, 2, 8, 8, 44⟩,
  ⟨279, 4, 8, 6, 44⟩,
  ⟨279, 5, 8, 8, 70⟩,
  ⟨279, 16, 8, 6, 42⟩,
  ⟨279, 17, 8, 8, 68⟩,
  ⟨279, 18, 8, 8, 68⟩,
  ⟨279, 20, 8, 8, 68⟩,
  ⟨279, 21, 8, 10, 80⟩,
  ⟨279, 256, 8, 8, 44⟩,
  ⟨279, 258, 8, 10, 70⟩,
  ⟨279, 260, 8, 8, 68⟩,
  ⟨279, 272, 8, 8, 68⟩,
  ⟨279, 274, 8, 10, 80⟩,
  ⟨279, 276, 8, 8, 78⟩,
  ⟨280, 8, 8, 10, 30⟩,
  ⟨280, 16, 8, 10, 30⟩,
  ⟨280, 256, 10, 8, 28⟩,
  ⟨280, 264, 8, 10, 40⟩,
  ⟨280, 272, 8, 10, 40⟩,
  ⟨281, 1, 8, 8, 36⟩,
  ⟨281, 8, 8, 8, 36⟩,
  ⟨281, 9, 8, 10, 52⟩,
  ⟨281, 16, 8, 8, 36⟩,
  ⟨281, 17, 8, 10, 54⟩,
  ⟨281, 256, 8, 8, 36⟩,
  ⟨281, 264, 8, 10, 54⟩,
  ⟨281, 272, 8, 8, 56⟩,
  ⟨282, 2, 8, 6, 38⟩,
  ⟨282, 8, 8, 8, 38⟩,
  ⟨282, 10, 8, 8, 56⟩,
  ⟨282, 16, 8, 10, 36⟩,
  ⟨282, 18, 8, 8, 54⟩,
  ⟨282, 256, 8, 8, 38⟩,
  ⟨282, 258, 8, 8, 54⟩,
  ⟨282, 264, 8, 8, 54⟩,
  ⟨282, 266, 8, 10, 58⟩,
  ⟨282, 272, 8, 10, 54⟩,
  ⟨282, 274, 8, 10, 56⟩]

theorem erdos1011PriceS10A5L9Range275Keys : erdos1011PriceS10A5L9Range275Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range275Domain 275 8 := by decide +kernel

theorem erdos1011PriceS10A5L9Range275Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range275Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range275 {R J : Nat}
    (hR : 275 ≤ R ∧ R < 283) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range275Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range275Keys erdos1011PriceS10A5L9Range275Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range275
