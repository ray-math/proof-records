import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range405Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range405Table : List Erdos1011PriceWitness := [
  ⟨405, 1, 10, 8, 50⟩,
  ⟨405, 4, 10, 6, 48⟩,
  ⟨405, 5, 10, 8, 80⟩,
  ⟨405, 16, 10, 8, 50⟩,
  ⟨405, 20, 10, 8, 80⟩,
  ⟨405, 128, 10, 10, 50⟩,
  ⟨405, 129, 8, 10, 80⟩,
  ⟨405, 132, 10, 10, 80⟩,
  ⟨405, 133, 8, 10, 90⟩,
  ⟨405, 144, 8, 10, 80⟩,
  ⟨405, 148, 8, 10, 90⟩,
  ⟨405, 256, 10, 10, 50⟩,
  ⟨405, 257, 8, 10, 80⟩,
  ⟨405, 260, 10, 10, 80⟩,
  ⟨405, 261, 8, 10, 90⟩,
  ⟨405, 272, 8, 10, 80⟩,
  ⟨405, 276, 8, 10, 90⟩,
  ⟨405, 384, 8, 10, 72⟩,
  ⟨405, 385, 6, 10, 80⟩,
  ⟨405, 388, 8, 10, 82⟩,
  ⟨405, 389, 8, 10, 74⟩,
  ⟨405, 400, 6, 10, 80⟩,
  ⟨405, 404, 8, 10, 74⟩,
  ⟨406, 2, 10, 8, 50⟩,
  ⟨406, 4, 10, 8, 50⟩,
  ⟨406, 16, 10, 6, 48⟩,
  ⟨406, 18, 10, 8, 80⟩,
  ⟨406, 20, 10, 8, 80⟩,
  ⟨406, 128, 10, 10, 50⟩,
  ⟨406, 130, 8, 10, 80⟩,
  ⟨406, 132, 8, 10, 80⟩,
  ⟨406, 144, 10, 10, 80⟩,
  ⟨406, 146, 8, 10, 90⟩,
  ⟨406, 148, 8, 10, 90⟩,
  ⟨406, 256, 10, 10, 50⟩,
  ⟨406, 258, 8, 10, 80⟩,
  ⟨406, 260, 8, 10, 80⟩,
  ⟨406, 272, 10, 10, 80⟩,
  ⟨406, 274, 8, 10, 90⟩,
  ⟨406, 276, 8, 10, 90⟩,
  ⟨406, 384, 8, 10, 72⟩,
  ⟨406, 386, 6, 10, 80⟩,
  ⟨406, 388, 6, 10, 80⟩,
  ⟨406, 400, 8, 10, 82⟩,
  ⟨406, 402, 8, 10, 74⟩,
  ⟨406, 404, 8, 10, 74⟩,
  ⟨407, 1, 8, 8, 56⟩,
  ⟨407, 2, 8, 8, 56⟩,
  ⟨407, 4, 8, 6, 56⟩,
  ⟨407, 5, 8, 8, 90⟩,
  ⟨407, 16, 8, 6, 56⟩,
  ⟨407, 18, 8, 8, 90⟩,
  ⟨407, 20, 8, 8, 90⟩,
  ⟨407, 128, 8, 8, 56⟩,
  ⟨407, 129, 8, 10, 88⟩,
  ⟨407, 130, 8, 10, 88⟩,
  ⟨407, 132, 8, 8, 90⟩,
  ⟨407, 133, 8, 10, 106⟩,
  ⟨407, 144, 8, 8, 90⟩,
  ⟨407, 146, 8, 10, 106⟩,
  ⟨407, 148, 8, 10, 108⟩,
  ⟨407, 256, 8, 8, 56⟩,
  ⟨407, 257, 8, 10, 88⟩,
  ⟨407, 258, 8, 10, 88⟩,
  ⟨407, 260, 8, 8, 90⟩,
  ⟨407, 261, 8, 10, 106⟩,
  ⟨407, 272, 8, 8, 90⟩,
  ⟨407, 274, 8, 10, 106⟩,
  ⟨407, 276, 8, 10, 108⟩,
  ⟨407, 384, 8, 10, 88⟩,
  ⟨407, 385, 6, 10, 100⟩,
  ⟨407, 386, 6, 10, 100⟩,
  ⟨407, 388, 8, 10, 106⟩,
  ⟨407, 389, 6, 10, 102⟩,
  ⟨407, 400, 8, 10, 106⟩,
  ⟨407, 402, 6, 10, 102⟩,
  ⟨407, 404, 8, 10, 108⟩]

theorem erdos1011PriceS10A5L5Range405Keys : erdos1011PriceS10A5L5Range405Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range405Domain 405 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range405Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range405Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range405 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 408) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range405Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range405Keys erdos1011PriceS10A5L5Range405Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range405
