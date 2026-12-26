import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange189Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange189Table : List Erdos1011PriceWitness := [
  ⟨189, 1, 8, 6, 56⟩,
  ⟨189, 4, 8, 6, 56⟩,
  ⟨189, 5, 8, 8, 90⟩,
  ⟨189, 8, 8, 8, 56⟩,
  ⟨189, 9, 8, 8, 90⟩,
  ⟨189, 16, 8, 8, 56⟩,
  ⟨189, 20, 8, 8, 90⟩,
  ⟨189, 32, 8, 8, 56⟩,
  ⟨189, 33, 8, 8, 90⟩,
  ⟨189, 36, 8, 8, 90⟩,
  ⟨189, 37, 8, 10, 110⟩,
  ⟨189, 40, 8, 10, 90⟩,
  ⟨189, 41, 8, 10, 110⟩,
  ⟨189, 48, 8, 10, 90⟩,
  ⟨189, 52, 8, 10, 110⟩,
  ⟨189, 128, 8, 8, 56⟩,
  ⟨189, 129, 8, 8, 90⟩,
  ⟨189, 132, 8, 8, 90⟩,
  ⟨189, 133, 8, 10, 110⟩,
  ⟨189, 136, 8, 10, 90⟩,
  ⟨189, 137, 8, 10, 110⟩,
  ⟨189, 144, 8, 10, 90⟩,
  ⟨189, 148, 8, 10, 110⟩,
  ⟨189, 160, 8, 10, 90⟩,
  ⟨189, 161, 8, 10, 110⟩,
  ⟨189, 164, 8, 10, 110⟩,
  ⟨189, 165, 8, 12, 118⟩,
  ⟨189, 168, 6, 12, 108⟩,
  ⟨189, 169, 6, 12, 114⟩,
  ⟨189, 176, 6, 12, 108⟩,
  ⟨189, 180, 6, 12, 114⟩,
  ⟨190, 2, 8, 6, 56⟩,
  ⟨190, 4, 8, 8, 56⟩,
  ⟨190, 8, 8, 8, 56⟩,
  ⟨190, 10, 8, 8, 90⟩,
  ⟨190, 16, 8, 6, 56⟩,
  ⟨190, 18, 8, 8, 90⟩,
  ⟨190, 20, 8, 8, 90⟩,
  ⟨190, 32, 8, 8, 56⟩,
  ⟨190, 34, 8, 8, 90⟩,
  ⟨190, 36, 8, 10, 90⟩,
  ⟨190, 40, 8, 10, 90⟩,
  ⟨190, 42, 8, 10, 110⟩,
  ⟨190, 48, 8, 8, 90⟩,
  ⟨190, 50, 8, 10, 110⟩,
  ⟨190, 52, 8, 10, 110⟩,
  ⟨190, 128, 8, 8, 56⟩,
  ⟨190, 130, 8, 8, 90⟩,
  ⟨190, 132, 8, 10, 90⟩,
  ⟨190, 136, 8, 10, 90⟩,
  ⟨190, 138, 8, 10, 110⟩,
  ⟨190, 144, 8, 8, 90⟩,
  ⟨190, 146, 8, 10, 110⟩,
  ⟨190, 148, 8, 10, 110⟩,
  ⟨190, 160, 8, 10, 90⟩,
  ⟨190, 162, 8, 10, 110⟩,
  ⟨190, 164, 6, 12, 108⟩,
  ⟨190, 168, 6, 12, 108⟩,
  ⟨190, 170, 6, 12, 114⟩,
  ⟨190, 176, 8, 10, 110⟩,
  ⟨190, 178, 8, 12, 118⟩,
  ⟨190, 180, 6, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange189Keys : erdos1011PriceS10A7L5EdgeRange189Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange189Domain 189 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange189Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange189Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange189 {R J : Nat}
    (hR : 189 ≤ R ∧ R < 191) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange189Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange189Keys erdos1011PriceS10A7L5EdgeRange189Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange189
