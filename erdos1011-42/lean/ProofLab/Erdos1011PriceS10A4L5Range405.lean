import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range405Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range405Table : List Erdos1011PriceWitness := [
  ⟨405, 1, 8, 8, 40⟩,
  ⟨405, 4, 8, 6, 40⟩,
  ⟨405, 5, 8, 8, 64⟩,
  ⟨405, 16, 8, 8, 40⟩,
  ⟨405, 20, 8, 8, 64⟩,
  ⟨405, 128, 8, 8, 40⟩,
  ⟨405, 129, 8, 8, 64⟩,
  ⟨405, 132, 8, 8, 64⟩,
  ⟨405, 133, 8, 8, 72⟩,
  ⟨405, 144, 8, 8, 64⟩,
  ⟨405, 148, 8, 8, 72⟩,
  ⟨405, 256, 8, 8, 40⟩,
  ⟨405, 257, 8, 8, 64⟩,
  ⟨405, 260, 8, 8, 64⟩,
  ⟨405, 261, 8, 8, 72⟩,
  ⟨405, 272, 8, 8, 64⟩,
  ⟨405, 276, 8, 8, 72⟩,
  ⟨405, 384, 8, 8, 64⟩,
  ⟨405, 385, 6, 8, 70⟩,
  ⟨405, 388, 8, 8, 72⟩,
  ⟨405, 389, 6, 8, 64⟩,
  ⟨405, 400, 6, 8, 70⟩,
  ⟨405, 404, 6, 8, 64⟩,
  ⟨406, 2, 8, 8, 40⟩,
  ⟨406, 4, 8, 8, 40⟩,
  ⟨406, 16, 8, 6, 40⟩,
  ⟨406, 18, 8, 8, 64⟩,
  ⟨406, 20, 8, 8, 64⟩,
  ⟨406, 128, 8, 8, 40⟩,
  ⟨406, 130, 8, 8, 64⟩,
  ⟨406, 132, 8, 8, 64⟩,
  ⟨406, 144, 8, 8, 64⟩,
  ⟨406, 146, 8, 8, 72⟩,
  ⟨406, 148, 8, 8, 72⟩,
  ⟨406, 256, 8, 8, 40⟩,
  ⟨406, 258, 8, 8, 64⟩,
  ⟨406, 260, 8, 8, 64⟩,
  ⟨406, 272, 8, 8, 64⟩,
  ⟨406, 274, 8, 8, 72⟩,
  ⟨406, 276, 8, 8, 72⟩,
  ⟨406, 384, 8, 8, 64⟩,
  ⟨406, 386, 6, 8, 70⟩,
  ⟨406, 388, 6, 8, 70⟩,
  ⟨406, 400, 8, 8, 72⟩,
  ⟨406, 402, 6, 8, 64⟩,
  ⟨406, 404, 6, 8, 64⟩,
  ⟨407, 1, 8, 8, 48⟩,
  ⟨407, 2, 8, 8, 48⟩,
  ⟨407, 4, 8, 6, 48⟩,
  ⟨407, 5, 8, 8, 80⟩,
  ⟨407, 16, 8, 6, 48⟩,
  ⟨407, 18, 8, 8, 80⟩,
  ⟨407, 20, 8, 8, 80⟩,
  ⟨407, 128, 8, 8, 48⟩,
  ⟨407, 129, 8, 8, 80⟩,
  ⟨407, 130, 8, 8, 80⟩,
  ⟨407, 132, 8, 8, 80⟩,
  ⟨407, 133, 6, 8, 96⟩,
  ⟨407, 144, 8, 8, 80⟩,
  ⟨407, 146, 6, 8, 96⟩,
  ⟨407, 148, 8, 8, 96⟩,
  ⟨407, 256, 8, 8, 48⟩,
  ⟨407, 257, 8, 8, 80⟩,
  ⟨407, 258, 8, 8, 80⟩,
  ⟨407, 260, 8, 8, 80⟩,
  ⟨407, 261, 6, 8, 96⟩,
  ⟨407, 272, 8, 8, 80⟩,
  ⟨407, 274, 6, 8, 96⟩,
  ⟨407, 276, 8, 8, 96⟩,
  ⟨407, 384, 8, 8, 80⟩,
  ⟨407, 385, 6, 8, 90⟩,
  ⟨407, 386, 6, 8, 90⟩,
  ⟨407, 388, 6, 8, 96⟩,
  ⟨407, 389, 6, 8, 90⟩,
  ⟨407, 400, 6, 8, 96⟩,
  ⟨407, 402, 6, 8, 90⟩,
  ⟨407, 404, 6, 8, 96⟩]

theorem erdos1011PriceS10A4L5Range405Keys : erdos1011PriceS10A4L5Range405Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range405Domain 405 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range405Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range405Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range405 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 408) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range405Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range405Keys erdos1011PriceS10A4L5Range405Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range405
