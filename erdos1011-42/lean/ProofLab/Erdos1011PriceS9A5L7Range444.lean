import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range444Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range444Table : List Erdos1011PriceWitness := [
  ⟨444, 4, 4, 4, 32⟩,
  ⟨444, 8, 4, 4, 32⟩,
  ⟨444, 16, 4, 4, 32⟩,
  ⟨444, 20, 4, 6, 50⟩,
  ⟨444, 32, 4, 4, 32⟩,
  ⟨444, 36, 4, 4, 50⟩,
  ⟨444, 40, 4, 6, 50⟩,
  ⟨444, 128, 4, 4, 32⟩,
  ⟨444, 132, 4, 6, 50⟩,
  ⟨444, 136, 4, 6, 50⟩,
  ⟨444, 144, 4, 6, 50⟩,
  ⟨444, 148, 4, 6, 64⟩,
  ⟨444, 160, 4, 6, 50⟩,
  ⟨444, 164, 4, 6, 62⟩,
  ⟨444, 168, 4, 6, 64⟩,
  ⟨444, 256, 4, 4, 32⟩,
  ⟨444, 260, 4, 6, 50⟩,
  ⟨444, 264, 4, 6, 50⟩,
  ⟨444, 272, 4, 6, 50⟩,
  ⟨444, 276, 4, 6, 64⟩,
  ⟨444, 288, 4, 6, 50⟩,
  ⟨444, 292, 4, 6, 62⟩,
  ⟨444, 296, 4, 6, 64⟩,
  ⟨444, 384, 4, 6, 50⟩,
  ⟨444, 388, 4, 6, 64⟩,
  ⟨444, 392, 3, 8, 63⟩,
  ⟨444, 400, 3, 8, 63⟩,
  ⟨444, 404, 3, 8, 70⟩,
  ⟨444, 416, 4, 6, 64⟩,
  ⟨444, 420, 2, 8, 70⟩,
  ⟨444, 424, 3, 8, 70⟩]

theorem erdos1011PriceS9A5L7Range444Keys : erdos1011PriceS9A5L7Range444Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range444Domain 444 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range444Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range444Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range444 {R J : Nat}
    (hR : 444 ≤ R ∧ R < 445) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range444Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range444Keys erdos1011PriceS9A5L7Range444Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range444
