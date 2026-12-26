import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range423Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range423Table : List Erdos1011PriceWitness := [
  ⟨423, 1, 6, 4, 34⟩,
  ⟨423, 2, 4, 6, 36⟩,
  ⟨423, 4, 6, 4, 36⟩,
  ⟨423, 5, 4, 4, 56⟩,
  ⟨423, 32, 6, 2, 34⟩,
  ⟨423, 33, 4, 4, 56⟩,
  ⟨423, 34, 4, 6, 54⟩,
  ⟨423, 36, 4, 4, 54⟩,
  ⟨423, 37, 4, 6, 66⟩,
  ⟨423, 128, 4, 6, 36⟩,
  ⟨423, 129, 4, 6, 54⟩,
  ⟨423, 130, 4, 6, 54⟩,
  ⟨423, 132, 4, 6, 54⟩,
  ⟨423, 133, 4, 6, 66⟩,
  ⟨423, 160, 4, 6, 54⟩,
  ⟨423, 161, 4, 6, 66⟩,
  ⟨423, 162, 4, 6, 66⟩,
  ⟨423, 164, 4, 6, 64⟩,
  ⟨423, 165, 4, 6, 72⟩,
  ⟨423, 256, 4, 6, 36⟩,
  ⟨423, 257, 4, 6, 54⟩,
  ⟨423, 258, 4, 6, 54⟩,
  ⟨423, 260, 4, 6, 54⟩,
  ⟨423, 261, 4, 6, 66⟩,
  ⟨423, 288, 4, 6, 54⟩,
  ⟨423, 289, 4, 6, 66⟩,
  ⟨423, 290, 4, 6, 66⟩,
  ⟨423, 292, 4, 6, 64⟩,
  ⟨423, 293, 4, 6, 72⟩,
  ⟨423, 384, 4, 6, 54⟩,
  ⟨423, 385, 3, 8, 66⟩,
  ⟨423, 386, 3, 8, 63⟩,
  ⟨423, 388, 3, 8, 65⟩,
  ⟨423, 389, 2, 8, 70⟩,
  ⟨423, 416, 4, 6, 66⟩,
  ⟨423, 417, 2, 8, 72⟩,
  ⟨423, 418, 2, 8, 68⟩,
  ⟨423, 420, 2, 8, 68⟩,
  ⟨423, 421, 2, 8, 72⟩,
  ⟨424, 8, 8, 4, 30⟩,
  ⟨424, 32, 8, 4, 30⟩,
  ⟨424, 40, 8, 6, 44⟩,
  ⟨424, 128, 6, 8, 32⟩,
  ⟨424, 136, 6, 8, 46⟩,
  ⟨424, 160, 6, 8, 46⟩,
  ⟨424, 168, 6, 8, 48⟩,
  ⟨424, 256, 6, 8, 32⟩,
  ⟨424, 264, 6, 8, 46⟩,
  ⟨424, 288, 6, 8, 46⟩,
  ⟨424, 296, 6, 8, 48⟩,
  ⟨424, 384, 4, 10, 40⟩,
  ⟨424, 392, 4, 10, 44⟩,
  ⟨424, 416, 4, 10, 44⟩,
  ⟨424, 424, 0, 10, 40⟩]

theorem erdos1011PriceS9A5L7Range423Keys : erdos1011PriceS9A5L7Range423Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range423Domain 423 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range423Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range423Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range423 {R J : Nat}
    (hR : 423 ≤ R ∧ R < 425) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range423Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range423Keys erdos1011PriceS9A5L7Range423Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range423
