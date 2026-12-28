import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range446Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range446Table : List Erdos1011PriceWitness := [
  ⟨446, 2, 4, 2, 28⟩,
  ⟨446, 4, 4, 4, 28⟩,
  ⟨446, 8, 4, 4, 28⟩,
  ⟨446, 10, 3, 5, 50⟩,
  ⟨446, 16, 4, 4, 28⟩,
  ⟨446, 18, 3, 5, 50⟩,
  ⟨446, 20, 3, 5, 50⟩,
  ⟨446, 32, 4, 2, 28⟩,
  ⟨446, 34, 3, 4, 48⟩,
  ⟨446, 36, 3, 5, 50⟩,
  ⟨446, 40, 3, 5, 50⟩,
  ⟨446, 42, 3, 5, 62⟩,
  ⟨446, 128, 4, 4, 28⟩,
  ⟨446, 130, 3, 5, 50⟩,
  ⟨446, 132, 3, 5, 50⟩,
  ⟨446, 136, 3, 5, 50⟩,
  ⟨446, 138, 3, 6, 64⟩,
  ⟨446, 144, 3, 5, 50⟩,
  ⟨446, 146, 3, 6, 64⟩,
  ⟨446, 148, 3, 7, 65⟩,
  ⟨446, 160, 3, 5, 50⟩,
  ⟨446, 162, 3, 5, 62⟩,
  ⟨446, 164, 3, 6, 64⟩,
  ⟨446, 168, 3, 6, 64⟩,
  ⟨446, 170, 3, 7, 73⟩,
  ⟨446, 256, 4, 4, 28⟩,
  ⟨446, 258, 3, 5, 50⟩,
  ⟨446, 260, 3, 5, 50⟩,
  ⟨446, 264, 3, 5, 50⟩,
  ⟨446, 266, 3, 6, 64⟩,
  ⟨446, 272, 3, 5, 50⟩,
  ⟨446, 274, 3, 6, 64⟩,
  ⟨446, 276, 3, 7, 65⟩,
  ⟨446, 288, 3, 5, 50⟩,
  ⟨446, 290, 3, 5, 62⟩,
  ⟨446, 292, 3, 6, 64⟩,
  ⟨446, 296, 3, 6, 64⟩,
  ⟨446, 298, 3, 7, 73⟩,
  ⟨446, 384, 3, 5, 50⟩,
  ⟨446, 386, 3, 6, 65⟩,
  ⟨446, 388, 3, 7, 65⟩,
  ⟨446, 392, 3, 7, 65⟩,
  ⟨446, 394, 2, 8, 74⟩,
  ⟨446, 400, 3, 7, 65⟩,
  ⟨446, 402, 2, 8, 72⟩,
  ⟨446, 404, 2, 8, 72⟩,
  ⟨446, 416, 3, 6, 65⟩,
  ⟨446, 418, 2, 8, 72⟩,
  ⟨446, 420, 2, 8, 72⟩,
  ⟨446, 424, 2, 8, 74⟩,
  ⟨446, 426, 2, 8, 78⟩]

theorem erdos1011PriceS9A5L7Range446Keys : erdos1011PriceS9A5L7Range446Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range446Domain 446 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range446Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range446Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range446 {R J : Nat}
    (hR : 446 ≤ R ∧ R < 447) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range446Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range446Keys erdos1011PriceS9A5L7Range446Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range446
