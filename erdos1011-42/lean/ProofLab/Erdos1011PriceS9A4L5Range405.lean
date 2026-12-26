import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range405Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range405Table : List Erdos1011PriceWitness := [
  ⟨405, 1, 8, 6, 40⟩,
  ⟨405, 4, 8, 4, 38⟩,
  ⟨405, 5, 8, 6, 64⟩,
  ⟨405, 16, 8, 6, 40⟩,
  ⟨405, 20, 8, 6, 64⟩,
  ⟨405, 128, 8, 8, 40⟩,
  ⟨405, 129, 6, 8, 62⟩,
  ⟨405, 132, 6, 8, 64⟩,
  ⟨405, 133, 6, 8, 70⟩,
  ⟨405, 144, 6, 8, 62⟩,
  ⟨405, 148, 6, 8, 70⟩,
  ⟨405, 256, 8, 8, 40⟩,
  ⟨405, 257, 6, 8, 62⟩,
  ⟨405, 260, 6, 8, 64⟩,
  ⟨405, 261, 6, 8, 70⟩,
  ⟨405, 272, 6, 8, 62⟩,
  ⟨405, 276, 6, 8, 70⟩,
  ⟨405, 384, 6, 8, 56⟩,
  ⟨405, 385, 4, 8, 60⟩,
  ⟨405, 388, 6, 8, 64⟩,
  ⟨405, 389, 4, 8, 58⟩,
  ⟨405, 400, 4, 8, 60⟩,
  ⟨405, 404, 4, 8, 58⟩,
  ⟨406, 2, 8, 6, 40⟩,
  ⟨406, 4, 8, 6, 40⟩,
  ⟨406, 16, 8, 4, 38⟩,
  ⟨406, 18, 8, 6, 64⟩,
  ⟨406, 20, 8, 6, 64⟩,
  ⟨406, 128, 8, 8, 40⟩,
  ⟨406, 130, 6, 8, 62⟩,
  ⟨406, 132, 6, 8, 62⟩,
  ⟨406, 144, 6, 8, 64⟩,
  ⟨406, 146, 6, 8, 70⟩,
  ⟨406, 148, 6, 8, 70⟩,
  ⟨406, 256, 8, 8, 40⟩,
  ⟨406, 258, 6, 8, 62⟩,
  ⟨406, 260, 6, 8, 62⟩,
  ⟨406, 272, 6, 8, 64⟩,
  ⟨406, 274, 6, 8, 70⟩,
  ⟨406, 276, 6, 8, 70⟩,
  ⟨406, 384, 6, 8, 56⟩,
  ⟨406, 386, 4, 8, 60⟩,
  ⟨406, 388, 4, 8, 60⟩,
  ⟨406, 400, 6, 8, 64⟩,
  ⟨406, 402, 4, 8, 58⟩,
  ⟨406, 404, 4, 8, 58⟩,
  ⟨407, 1, 6, 6, 44⟩,
  ⟨407, 2, 6, 6, 44⟩,
  ⟨407, 4, 6, 4, 44⟩,
  ⟨407, 5, 6, 6, 70⟩,
  ⟨407, 16, 6, 4, 44⟩,
  ⟨407, 18, 6, 6, 70⟩,
  ⟨407, 20, 6, 6, 70⟩,
  ⟨407, 128, 6, 6, 44⟩,
  ⟨407, 129, 6, 8, 68⟩,
  ⟨407, 130, 6, 8, 68⟩,
  ⟨407, 132, 6, 6, 70⟩,
  ⟨407, 133, 4, 8, 82⟩,
  ⟨407, 144, 6, 6, 70⟩,
  ⟨407, 146, 4, 8, 82⟩,
  ⟨407, 148, 6, 8, 84⟩,
  ⟨407, 256, 6, 6, 44⟩,
  ⟨407, 257, 6, 8, 68⟩,
  ⟨407, 258, 6, 8, 68⟩,
  ⟨407, 260, 6, 6, 70⟩,
  ⟨407, 261, 4, 8, 82⟩,
  ⟨407, 272, 6, 6, 70⟩,
  ⟨407, 274, 4, 8, 82⟩,
  ⟨407, 276, 6, 8, 84⟩,
  ⟨407, 384, 6, 8, 68⟩,
  ⟨407, 385, 4, 8, 74⟩,
  ⟨407, 386, 4, 8, 74⟩,
  ⟨407, 388, 4, 8, 82⟩,
  ⟨407, 389, 4, 8, 76⟩,
  ⟨407, 400, 4, 8, 82⟩,
  ⟨407, 402, 4, 8, 76⟩,
  ⟨407, 404, 4, 8, 84⟩]

theorem erdos1011PriceS9A4L5Range405Keys : erdos1011PriceS9A4L5Range405Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range405Domain 405 3 := by decide +kernel

theorem erdos1011PriceS9A4L5Range405Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range405Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range405 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 408) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range405Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range405Keys erdos1011PriceS9A4L5Range405Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range405
