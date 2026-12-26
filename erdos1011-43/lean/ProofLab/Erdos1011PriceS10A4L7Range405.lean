import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range405Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range405Table : List Erdos1011PriceWitness := [
  ⟨405, 1, 8, 6, 40⟩,
  ⟨405, 4, 8, 6, 38⟩,
  ⟨405, 5, 8, 6, 64⟩,
  ⟨405, 16, 8, 6, 40⟩,
  ⟨405, 17, 8, 6, 64⟩,
  ⟨405, 20, 8, 6, 64⟩,
  ⟨405, 21, 8, 8, 72⟩,
  ⟨405, 128, 8, 8, 40⟩,
  ⟨405, 129, 8, 8, 64⟩,
  ⟨405, 132, 8, 8, 64⟩,
  ⟨405, 133, 8, 8, 72⟩,
  ⟨405, 144, 8, 8, 64⟩,
  ⟨405, 145, 8, 8, 72⟩,
  ⟨405, 148, 8, 8, 72⟩,
  ⟨405, 149, 8, 8, 64⟩,
  ⟨405, 256, 8, 8, 40⟩,
  ⟨405, 257, 8, 8, 64⟩,
  ⟨405, 260, 8, 8, 64⟩,
  ⟨405, 261, 8, 8, 72⟩,
  ⟨405, 272, 8, 8, 64⟩,
  ⟨405, 273, 8, 8, 72⟩,
  ⟨405, 276, 8, 8, 72⟩,
  ⟨405, 277, 8, 8, 64⟩,
  ⟨405, 384, 6, 8, 56⟩,
  ⟨405, 385, 4, 8, 62⟩,
  ⟨405, 388, 6, 8, 64⟩,
  ⟨405, 389, 4, 8, 58⟩,
  ⟨405, 400, 4, 8, 62⟩,
  ⟨405, 401, 4, 8, 52⟩,
  ⟨405, 404, 4, 8, 58⟩,
  ⟨406, 2, 8, 8, 40⟩,
  ⟨406, 4, 8, 6, 40⟩,
  ⟨406, 16, 8, 6, 38⟩,
  ⟨406, 18, 8, 8, 64⟩,
  ⟨406, 20, 8, 8, 64⟩,
  ⟨406, 128, 8, 8, 40⟩,
  ⟨406, 130, 6, 8, 64⟩,
  ⟨406, 132, 8, 8, 64⟩,
  ⟨406, 144, 8, 8, 64⟩,
  ⟨406, 146, 6, 8, 72⟩,
  ⟨406, 148, 8, 8, 72⟩,
  ⟨406, 256, 8, 8, 40⟩,
  ⟨406, 258, 6, 8, 64⟩,
  ⟨406, 260, 8, 8, 64⟩,
  ⟨406, 272, 8, 8, 64⟩,
  ⟨406, 274, 6, 8, 72⟩,
  ⟨406, 276, 8, 8, 72⟩,
  ⟨406, 384, 6, 8, 58⟩,
  ⟨406, 386, 6, 8, 62⟩,
  ⟨406, 388, 6, 8, 64⟩,
  ⟨406, 400, 6, 8, 66⟩,
  ⟨406, 402, 6, 8, 58⟩,
  ⟨406, 404, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range405Keys : erdos1011PriceS10A4L7Range405Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range405Domain 405 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range405Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range405Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range405 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 407) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range405Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range405Keys erdos1011PriceS10A4L7Range405Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range405
