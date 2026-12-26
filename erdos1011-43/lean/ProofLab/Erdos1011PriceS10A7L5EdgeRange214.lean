import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange214Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange214Table : List Erdos1011PriceWitness := [
  ⟨214, 2, 10, 8, 54⟩,
  ⟨214, 4, 10, 8, 54⟩,
  ⟨214, 16, 10, 6, 52⟩,
  ⟨214, 18, 10, 8, 84⟩,
  ⟨214, 20, 10, 8, 84⟩,
  ⟨214, 64, 10, 10, 54⟩,
  ⟨214, 66, 10, 10, 86⟩,
  ⟨214, 68, 10, 10, 86⟩,
  ⟨214, 80, 10, 10, 84⟩,
  ⟨214, 82, 10, 10, 98⟩,
  ⟨214, 84, 10, 10, 98⟩,
  ⟨214, 128, 10, 10, 54⟩,
  ⟨214, 130, 10, 10, 86⟩,
  ⟨214, 132, 10, 10, 86⟩,
  ⟨214, 144, 10, 10, 84⟩,
  ⟨214, 146, 10, 10, 98⟩,
  ⟨214, 148, 10, 10, 98⟩,
  ⟨214, 192, 8, 12, 78⟩,
  ⟨214, 194, 6, 12, 90⟩,
  ⟨214, 196, 6, 12, 90⟩,
  ⟨214, 208, 8, 12, 90⟩,
  ⟨214, 210, 8, 12, 88⟩,
  ⟨214, 212, 8, 12, 88⟩,
  ⟨215, 1, 8, 8, 56⟩,
  ⟨215, 2, 8, 8, 56⟩,
  ⟨215, 4, 8, 6, 56⟩,
  ⟨215, 5, 8, 8, 90⟩,
  ⟨215, 16, 8, 6, 56⟩,
  ⟨215, 18, 8, 8, 90⟩,
  ⟨215, 20, 8, 8, 90⟩,
  ⟨215, 64, 8, 8, 56⟩,
  ⟨215, 65, 8, 10, 90⟩,
  ⟨215, 66, 8, 10, 90⟩,
  ⟨215, 68, 8, 8, 90⟩,
  ⟨215, 69, 8, 10, 110⟩,
  ⟨215, 80, 8, 8, 90⟩,
  ⟨215, 82, 8, 10, 110⟩,
  ⟨215, 84, 8, 10, 110⟩,
  ⟨215, 128, 8, 8, 56⟩,
  ⟨215, 129, 8, 10, 90⟩,
  ⟨215, 130, 8, 10, 90⟩,
  ⟨215, 132, 8, 8, 90⟩,
  ⟨215, 133, 8, 10, 110⟩,
  ⟨215, 144, 8, 8, 90⟩,
  ⟨215, 146, 8, 10, 110⟩,
  ⟨215, 148, 8, 10, 110⟩,
  ⟨215, 192, 8, 10, 90⟩,
  ⟨215, 193, 6, 12, 108⟩,
  ⟨215, 194, 6, 12, 108⟩,
  ⟨215, 196, 8, 10, 110⟩,
  ⟨215, 197, 6, 12, 114⟩,
  ⟨215, 208, 8, 10, 110⟩,
  ⟨215, 210, 6, 12, 114⟩,
  ⟨215, 212, 8, 12, 118⟩,
  ⟨216, 8, 10, 10, 44⟩,
  ⟨216, 16, 10, 10, 44⟩,
  ⟨216, 64, 10, 10, 44⟩,
  ⟨216, 72, 10, 12, 66⟩,
  ⟨216, 80, 10, 12, 66⟩,
  ⟨216, 128, 10, 10, 44⟩,
  ⟨216, 136, 10, 12, 66⟩,
  ⟨216, 144, 10, 12, 66⟩,
  ⟨216, 192, 8, 12, 66⟩,
  ⟨216, 200, 8, 12, 70⟩,
  ⟨216, 208, 8, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange214Keys : erdos1011PriceS10A7L5EdgeRange214Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange214Domain 214 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange214Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange214Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange214 {R J : Nat}
    (hR : 214 ≤ R ∧ R < 217) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange214Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange214Keys erdos1011PriceS10A7L5EdgeRange214Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange214
