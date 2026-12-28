import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range405Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range405Table : List Erdos1011PriceWitness := [
  ⟨405, 1, 8, 6, 44⟩,
  ⟨405, 4, 8, 4, 42⟩,
  ⟨405, 5, 8, 6, 68⟩,
  ⟨405, 16, 8, 6, 44⟩,
  ⟨405, 20, 8, 6, 68⟩,
  ⟨405, 128, 8, 8, 44⟩,
  ⟨405, 129, 6, 8, 70⟩,
  ⟨405, 132, 8, 8, 68⟩,
  ⟨405, 133, 6, 8, 80⟩,
  ⟨405, 144, 6, 8, 70⟩,
  ⟨405, 148, 6, 8, 80⟩,
  ⟨405, 256, 8, 8, 44⟩,
  ⟨405, 257, 6, 8, 70⟩,
  ⟨405, 260, 8, 8, 68⟩,
  ⟨405, 261, 6, 8, 80⟩,
  ⟨405, 272, 6, 8, 70⟩,
  ⟨405, 276, 6, 8, 80⟩,
  ⟨405, 384, 6, 10, 60⟩,
  ⟨405, 385, 4, 10, 66⟩,
  ⟨405, 388, 6, 10, 70⟩,
  ⟨405, 389, 4, 10, 66⟩,
  ⟨405, 400, 4, 10, 66⟩,
  ⟨405, 404, 4, 10, 66⟩,
  ⟨406, 2, 8, 6, 44⟩,
  ⟨406, 4, 8, 6, 44⟩,
  ⟨406, 16, 8, 4, 42⟩,
  ⟨406, 18, 8, 6, 68⟩,
  ⟨406, 20, 8, 6, 68⟩,
  ⟨406, 128, 8, 8, 44⟩,
  ⟨406, 130, 6, 8, 70⟩,
  ⟨406, 132, 6, 8, 70⟩,
  ⟨406, 144, 8, 8, 68⟩,
  ⟨406, 146, 6, 8, 80⟩,
  ⟨406, 148, 6, 8, 80⟩,
  ⟨406, 256, 8, 8, 44⟩,
  ⟨406, 258, 6, 8, 70⟩,
  ⟨406, 260, 6, 8, 70⟩,
  ⟨406, 272, 8, 8, 68⟩,
  ⟨406, 274, 6, 8, 80⟩,
  ⟨406, 276, 6, 8, 80⟩,
  ⟨406, 384, 6, 10, 60⟩,
  ⟨406, 386, 4, 10, 66⟩,
  ⟨406, 388, 4, 10, 66⟩,
  ⟨406, 400, 6, 10, 70⟩,
  ⟨406, 402, 4, 10, 66⟩,
  ⟨406, 404, 4, 10, 66⟩,
  ⟨407, 1, 6, 6, 44⟩,
  ⟨407, 2, 6, 6, 44⟩,
  ⟨407, 4, 6, 4, 44⟩,
  ⟨407, 5, 6, 6, 70⟩,
  ⟨407, 16, 6, 4, 44⟩,
  ⟨407, 18, 6, 6, 70⟩,
  ⟨407, 20, 6, 6, 70⟩,
  ⟨407, 128, 6, 6, 44⟩,
  ⟨407, 129, 6, 8, 70⟩,
  ⟨407, 130, 6, 8, 70⟩,
  ⟨407, 132, 6, 6, 70⟩,
  ⟨407, 133, 5, 8, 86⟩,
  ⟨407, 144, 6, 6, 70⟩,
  ⟨407, 146, 5, 8, 86⟩,
  ⟨407, 148, 6, 8, 86⟩,
  ⟨407, 256, 6, 6, 44⟩,
  ⟨407, 257, 6, 8, 70⟩,
  ⟨407, 258, 6, 8, 70⟩,
  ⟨407, 260, 6, 6, 70⟩,
  ⟨407, 261, 5, 8, 86⟩,
  ⟨407, 272, 6, 6, 70⟩,
  ⟨407, 274, 5, 8, 86⟩,
  ⟨407, 276, 6, 8, 86⟩,
  ⟨407, 384, 6, 8, 70⟩,
  ⟨407, 385, 4, 10, 80⟩,
  ⟨407, 386, 4, 10, 80⟩,
  ⟨407, 388, 4, 8, 86⟩,
  ⟨407, 389, 4, 10, 84⟩,
  ⟨407, 400, 4, 8, 86⟩,
  ⟨407, 402, 4, 10, 84⟩,
  ⟨407, 404, 4, 10, 92⟩]

theorem erdos1011PriceS9A5L5Range405Keys : erdos1011PriceS9A5L5Range405Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range405Domain 405 3 := by decide +kernel

theorem erdos1011PriceS9A5L5Range405Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range405Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range405 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 408) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range405Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range405Keys erdos1011PriceS9A5L5Range405Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range405
