import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range443Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range443Table : List Erdos1011PriceWitness := [
  ⟨443, 1, 4, 2, 34⟩,
  ⟨443, 2, 4, 2, 34⟩,
  ⟨443, 8, 4, 2, 34⟩,
  ⟨443, 9, 4, 4, 54⟩,
  ⟨443, 10, 4, 4, 56⟩,
  ⟨443, 16, 4, 4, 34⟩,
  ⟨443, 17, 4, 4, 56⟩,
  ⟨443, 18, 4, 4, 56⟩,
  ⟨443, 32, 4, 2, 34⟩,
  ⟨443, 33, 4, 4, 56⟩,
  ⟨443, 34, 4, 4, 54⟩,
  ⟨443, 40, 4, 4, 54⟩,
  ⟨443, 41, 4, 4, 70⟩,
  ⟨443, 42, 4, 4, 70⟩,
  ⟨443, 128, 4, 4, 34⟩,
  ⟨443, 129, 4, 4, 56⟩,
  ⟨443, 130, 4, 4, 56⟩,
  ⟨443, 136, 4, 4, 56⟩,
  ⟨443, 137, 3, 6, 68⟩,
  ⟨443, 138, 3, 6, 71⟩,
  ⟨443, 144, 3, 6, 54⟩,
  ⟨443, 145, 3, 7, 67⟩,
  ⟨443, 146, 3, 7, 67⟩,
  ⟨443, 160, 4, 4, 56⟩,
  ⟨443, 161, 3, 6, 71⟩,
  ⟨443, 162, 3, 6, 68⟩,
  ⟨443, 168, 3, 6, 68⟩,
  ⟨443, 169, 3, 6, 79⟩,
  ⟨443, 170, 3, 6, 79⟩,
  ⟨443, 256, 4, 4, 34⟩,
  ⟨443, 257, 4, 4, 56⟩,
  ⟨443, 258, 4, 4, 56⟩,
  ⟨443, 264, 4, 4, 56⟩,
  ⟨443, 265, 3, 6, 68⟩,
  ⟨443, 266, 3, 6, 71⟩,
  ⟨443, 272, 3, 6, 54⟩,
  ⟨443, 273, 3, 7, 67⟩,
  ⟨443, 274, 3, 7, 67⟩,
  ⟨443, 288, 4, 4, 56⟩,
  ⟨443, 289, 3, 6, 71⟩,
  ⟨443, 290, 3, 6, 68⟩,
  ⟨443, 296, 3, 6, 68⟩,
  ⟨443, 297, 3, 6, 79⟩,
  ⟨443, 298, 3, 6, 79⟩,
  ⟨443, 384, 3, 6, 54⟩,
  ⟨443, 385, 2, 8, 66⟩,
  ⟨443, 386, 2, 8, 66⟩,
  ⟨443, 392, 3, 7, 67⟩,
  ⟨443, 393, 2, 8, 70⟩,
  ⟨443, 394, 2, 8, 74⟩,
  ⟨443, 400, 2, 8, 62⟩,
  ⟨443, 401, 2, 8, 68⟩,
  ⟨443, 402, 2, 8, 68⟩,
  ⟨443, 416, 3, 7, 67⟩,
  ⟨443, 417, 2, 8, 74⟩,
  ⟨443, 418, 2, 8, 70⟩,
  ⟨443, 424, 2, 8, 72⟩,
  ⟨443, 425, 2, 8, 76⟩,
  ⟨443, 426, 2, 8, 76⟩]

theorem erdos1011PriceS9A5L7Range443Keys : erdos1011PriceS9A5L7Range443Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range443Domain 443 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range443Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range443Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range443 {R J : Nat}
    (hR : 443 ≤ R ∧ R < 444) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range443Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range443Keys erdos1011PriceS9A5L7Range443Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range443
