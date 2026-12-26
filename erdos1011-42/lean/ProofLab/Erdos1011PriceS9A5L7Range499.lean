import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range499Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range499Table : List Erdos1011PriceWitness := [
  ⟨499, 1, 4, 4, 28⟩,
  ⟨499, 2, 4, 2, 28⟩,
  ⟨499, 16, 4, 2, 28⟩,
  ⟨499, 17, 3, 5, 50⟩,
  ⟨499, 18, 3, 4, 48⟩,
  ⟨499, 32, 4, 4, 28⟩,
  ⟨499, 33, 3, 5, 50⟩,
  ⟨499, 34, 3, 5, 50⟩,
  ⟨499, 64, 4, 4, 28⟩,
  ⟨499, 66, 3, 5, 50⟩,
  ⟨499, 80, 3, 5, 50⟩,
  ⟨499, 82, 3, 5, 62⟩,
  ⟨499, 128, 4, 4, 28⟩,
  ⟨499, 129, 3, 5, 50⟩,
  ⟨499, 130, 3, 5, 50⟩,
  ⟨499, 144, 3, 5, 50⟩,
  ⟨499, 145, 3, 6, 64⟩,
  ⟨499, 146, 3, 5, 62⟩,
  ⟨499, 160, 3, 5, 50⟩,
  ⟨499, 161, 3, 7, 65⟩,
  ⟨499, 162, 3, 6, 64⟩,
  ⟨499, 192, 3, 5, 50⟩,
  ⟨499, 194, 3, 6, 64⟩,
  ⟨499, 208, 3, 6, 64⟩,
  ⟨499, 210, 3, 7, 73⟩,
  ⟨499, 256, 4, 4, 28⟩,
  ⟨499, 257, 3, 5, 50⟩,
  ⟨499, 258, 3, 5, 50⟩,
  ⟨499, 272, 3, 5, 50⟩,
  ⟨499, 273, 3, 6, 64⟩,
  ⟨499, 274, 3, 5, 62⟩,
  ⟨499, 288, 3, 5, 50⟩,
  ⟨499, 289, 3, 7, 65⟩,
  ⟨499, 290, 3, 6, 64⟩,
  ⟨499, 320, 3, 5, 50⟩,
  ⟨499, 322, 3, 6, 64⟩,
  ⟨499, 336, 3, 6, 64⟩,
  ⟨499, 338, 3, 7, 73⟩,
  ⟨499, 384, 3, 5, 50⟩,
  ⟨499, 385, 3, 7, 65⟩,
  ⟨499, 386, 3, 6, 65⟩,
  ⟨499, 400, 3, 6, 65⟩,
  ⟨499, 401, 2, 8, 72⟩,
  ⟨499, 402, 2, 8, 72⟩,
  ⟨499, 416, 3, 7, 65⟩,
  ⟨499, 417, 2, 8, 72⟩,
  ⟨499, 418, 2, 8, 72⟩,
  ⟨499, 448, 3, 7, 65⟩,
  ⟨499, 450, 2, 8, 74⟩,
  ⟨499, 464, 2, 8, 74⟩,
  ⟨499, 466, 2, 8, 78⟩]

theorem erdos1011PriceS9A5L7Range499Keys : erdos1011PriceS9A5L7Range499Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range499Domain 499 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range499Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range499Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range499 {R J : Nat}
    (hR : 499 ≤ R ∧ R < 500) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range499Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range499Keys erdos1011PriceS9A5L7Range499Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range499
