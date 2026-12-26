import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range405Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range405Table : List Erdos1011PriceWitness := [
  ⟨405, 1, 6, 4, 38⟩,
  ⟨405, 4, 6, 4, 36⟩,
  ⟨405, 5, 6, 4, 56⟩,
  ⟨405, 16, 6, 4, 38⟩,
  ⟨405, 17, 6, 4, 56⟩,
  ⟨405, 20, 6, 4, 56⟩,
  ⟨405, 21, 6, 6, 62⟩,
  ⟨405, 128, 6, 8, 36⟩,
  ⟨405, 129, 6, 8, 56⟩,
  ⟨405, 132, 6, 6, 56⟩,
  ⟨405, 133, 6, 8, 64⟩,
  ⟨405, 144, 6, 8, 56⟩,
  ⟨405, 145, 6, 8, 64⟩,
  ⟨405, 148, 6, 8, 64⟩,
  ⟨405, 149, 6, 8, 60⟩,
  ⟨405, 256, 6, 8, 36⟩,
  ⟨405, 257, 6, 8, 56⟩,
  ⟨405, 260, 6, 6, 56⟩,
  ⟨405, 261, 6, 8, 64⟩,
  ⟨405, 272, 6, 8, 56⟩,
  ⟨405, 273, 6, 8, 64⟩,
  ⟨405, 276, 6, 8, 64⟩,
  ⟨405, 277, 6, 8, 60⟩,
  ⟨405, 384, 4, 8, 48⟩,
  ⟨405, 385, 3, 8, 55⟩,
  ⟨405, 388, 2, 8, 56⟩,
  ⟨405, 389, 0, 10, 56⟩,
  ⟨405, 400, 3, 8, 55⟩,
  ⟨405, 401, 0, 10, 50⟩,
  ⟨405, 404, 0, 10, 56⟩,
  ⟨405, 405, 0, 10, 50⟩,
  ⟨406, 2, 6, 6, 34⟩,
  ⟨406, 4, 6, 4, 34⟩,
  ⟨406, 16, 6, 4, 32⟩,
  ⟨406, 18, 6, 6, 52⟩,
  ⟨406, 20, 6, 6, 52⟩,
  ⟨406, 128, 6, 6, 34⟩,
  ⟨406, 130, 4, 8, 54⟩,
  ⟨406, 132, 6, 6, 54⟩,
  ⟨406, 144, 6, 6, 52⟩,
  ⟨406, 146, 4, 8, 62⟩,
  ⟨406, 148, 6, 8, 62⟩,
  ⟨406, 256, 6, 6, 34⟩,
  ⟨406, 258, 4, 8, 54⟩,
  ⟨406, 260, 6, 6, 54⟩,
  ⟨406, 272, 6, 6, 52⟩,
  ⟨406, 274, 4, 8, 62⟩,
  ⟨406, 276, 6, 8, 62⟩,
  ⟨406, 384, 4, 8, 48⟩,
  ⟨406, 386, 3, 8, 56⟩,
  ⟨406, 388, 4, 8, 56⟩,
  ⟨406, 400, 4, 8, 56⟩,
  ⟨406, 402, 2, 8, 58⟩,
  ⟨406, 404, 4, 8, 60⟩]

theorem erdos1011PriceS9A5L7Range405Keys : erdos1011PriceS9A5L7Range405Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range405Domain 405 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range405Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range405Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range405 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 407) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range405Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range405Keys erdos1011PriceS9A5L7Range405Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range405
