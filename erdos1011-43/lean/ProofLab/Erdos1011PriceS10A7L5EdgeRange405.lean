import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange405Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange405Table : List Erdos1011PriceWitness := [
  ⟨405, 1, 10, 8, 54⟩,
  ⟨405, 4, 10, 6, 52⟩,
  ⟨405, 5, 10, 8, 84⟩,
  ⟨405, 16, 10, 8, 54⟩,
  ⟨405, 20, 10, 8, 84⟩,
  ⟨405, 128, 10, 10, 54⟩,
  ⟨405, 129, 10, 10, 86⟩,
  ⟨405, 132, 10, 10, 84⟩,
  ⟨405, 133, 10, 10, 98⟩,
  ⟨405, 144, 10, 10, 86⟩,
  ⟨405, 148, 10, 10, 98⟩,
  ⟨405, 256, 10, 10, 54⟩,
  ⟨405, 257, 10, 10, 86⟩,
  ⟨405, 260, 10, 10, 84⟩,
  ⟨405, 261, 10, 10, 98⟩,
  ⟨405, 272, 10, 10, 86⟩,
  ⟨405, 276, 10, 10, 98⟩,
  ⟨405, 384, 8, 12, 78⟩,
  ⟨405, 385, 6, 12, 90⟩,
  ⟨405, 388, 8, 12, 90⟩,
  ⟨405, 389, 8, 12, 88⟩,
  ⟨405, 400, 6, 12, 90⟩,
  ⟨405, 404, 8, 12, 88⟩,
  ⟨406, 2, 10, 8, 54⟩,
  ⟨406, 4, 10, 8, 54⟩,
  ⟨406, 16, 10, 6, 52⟩,
  ⟨406, 18, 10, 8, 84⟩,
  ⟨406, 20, 10, 8, 84⟩,
  ⟨406, 128, 10, 10, 54⟩,
  ⟨406, 130, 10, 10, 86⟩,
  ⟨406, 132, 10, 10, 86⟩,
  ⟨406, 144, 10, 10, 84⟩,
  ⟨406, 146, 10, 10, 98⟩,
  ⟨406, 148, 10, 10, 98⟩,
  ⟨406, 256, 10, 10, 54⟩,
  ⟨406, 258, 10, 10, 86⟩,
  ⟨406, 260, 10, 10, 86⟩,
  ⟨406, 272, 10, 10, 84⟩,
  ⟨406, 274, 10, 10, 98⟩,
  ⟨406, 276, 10, 10, 98⟩,
  ⟨406, 384, 8, 12, 78⟩,
  ⟨406, 386, 6, 12, 90⟩,
  ⟨406, 388, 6, 12, 90⟩,
  ⟨406, 400, 8, 12, 90⟩,
  ⟨406, 402, 8, 12, 88⟩,
  ⟨406, 404, 8, 12, 88⟩,
  ⟨407, 1, 8, 8, 56⟩,
  ⟨407, 2, 8, 8, 56⟩,
  ⟨407, 4, 8, 6, 56⟩,
  ⟨407, 5, 8, 8, 90⟩,
  ⟨407, 16, 8, 6, 56⟩,
  ⟨407, 18, 8, 8, 90⟩,
  ⟨407, 20, 8, 8, 90⟩,
  ⟨407, 128, 8, 8, 56⟩,
  ⟨407, 129, 8, 10, 90⟩,
  ⟨407, 130, 8, 10, 90⟩,
  ⟨407, 132, 8, 8, 90⟩,
  ⟨407, 133, 8, 10, 110⟩,
  ⟨407, 144, 8, 8, 90⟩,
  ⟨407, 146, 8, 10, 110⟩,
  ⟨407, 148, 8, 10, 110⟩,
  ⟨407, 256, 8, 8, 56⟩,
  ⟨407, 257, 8, 10, 90⟩,
  ⟨407, 258, 8, 10, 90⟩,
  ⟨407, 260, 8, 8, 90⟩,
  ⟨407, 261, 8, 10, 110⟩,
  ⟨407, 272, 8, 8, 90⟩,
  ⟨407, 274, 8, 10, 110⟩,
  ⟨407, 276, 8, 10, 110⟩,
  ⟨407, 384, 8, 10, 90⟩,
  ⟨407, 385, 6, 12, 108⟩,
  ⟨407, 386, 6, 12, 108⟩,
  ⟨407, 388, 8, 10, 110⟩,
  ⟨407, 389, 6, 12, 114⟩,
  ⟨407, 400, 8, 10, 110⟩,
  ⟨407, 402, 6, 12, 114⟩,
  ⟨407, 404, 8, 12, 118⟩]

theorem erdos1011PriceS10A7L5EdgeRange405Keys : erdos1011PriceS10A7L5EdgeRange405Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange405Domain 405 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange405Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange405Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange405 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 408) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange405Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange405Keys erdos1011PriceS10A7L5EdgeRange405Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange405
