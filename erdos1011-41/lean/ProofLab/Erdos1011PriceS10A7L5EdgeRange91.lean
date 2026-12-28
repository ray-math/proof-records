import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange91Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange91Table : List Erdos1011PriceWitness := [
  ⟨91, 1, 10, 10, 56⟩,
  ⟨91, 2, 10, 8, 56⟩,
  ⟨91, 8, 10, 8, 56⟩,
  ⟨91, 9, 10, 10, 88⟩,
  ⟨91, 10, 10, 10, 88⟩,
  ⟨91, 16, 10, 10, 56⟩,
  ⟨91, 18, 10, 10, 88⟩,
  ⟨91, 64, 10, 10, 56⟩,
  ⟨91, 65, 10, 12, 88⟩,
  ⟨91, 66, 10, 10, 88⟩,
  ⟨91, 72, 10, 10, 88⟩,
  ⟨91, 73, 10, 12, 102⟩,
  ⟨91, 74, 10, 12, 102⟩,
  ⟨91, 80, 10, 12, 88⟩,
  ⟨91, 82, 10, 12, 102⟩,
  ⟨92, 4, 10, 10, 52⟩,
  ⟨92, 8, 10, 12, 50⟩,
  ⟨92, 16, 10, 10, 52⟩,
  ⟨92, 20, 10, 12, 72⟩,
  ⟨92, 64, 10, 12, 50⟩,
  ⟨92, 68, 10, 12, 72⟩,
  ⟨92, 72, 10, 12, 72⟩,
  ⟨92, 80, 10, 12, 72⟩,
  ⟨92, 84, 10, 12, 76⟩,
  ⟨93, 1, 10, 8, 56⟩,
  ⟨93, 4, 10, 8, 56⟩,
  ⟨93, 5, 10, 10, 88⟩,
  ⟨93, 8, 10, 10, 56⟩,
  ⟨93, 9, 10, 10, 88⟩,
  ⟨93, 16, 10, 10, 56⟩,
  ⟨93, 20, 10, 10, 88⟩,
  ⟨93, 64, 10, 10, 56⟩,
  ⟨93, 65, 10, 10, 88⟩,
  ⟨93, 68, 10, 10, 88⟩,
  ⟨93, 69, 10, 12, 102⟩,
  ⟨93, 72, 10, 12, 88⟩,
  ⟨93, 73, 10, 12, 102⟩,
  ⟨93, 80, 10, 12, 88⟩,
  ⟨93, 84, 10, 12, 102⟩,
  ⟨94, 2, 10, 8, 56⟩,
  ⟨94, 4, 10, 10, 56⟩,
  ⟨94, 8, 10, 10, 56⟩,
  ⟨94, 10, 10, 10, 88⟩,
  ⟨94, 16, 10, 8, 56⟩,
  ⟨94, 18, 10, 10, 88⟩,
  ⟨94, 20, 10, 10, 88⟩,
  ⟨94, 64, 10, 10, 56⟩,
  ⟨94, 66, 10, 10, 88⟩,
  ⟨94, 68, 10, 12, 88⟩,
  ⟨94, 72, 10, 12, 88⟩,
  ⟨94, 74, 10, 12, 102⟩,
  ⟨94, 80, 10, 10, 88⟩,
  ⟨94, 82, 10, 12, 102⟩,
  ⟨94, 84, 10, 12, 102⟩,
  ⟨95, 1, 8, 8, 60⟩,
  ⟨95, 2, 8, 8, 60⟩,
  ⟨95, 4, 8, 8, 60⟩,
  ⟨95, 5, 8, 10, 94⟩,
  ⟨95, 8, 8, 8, 60⟩,
  ⟨95, 9, 8, 10, 94⟩,
  ⟨95, 10, 8, 10, 94⟩,
  ⟨95, 16, 8, 8, 60⟩,
  ⟨95, 18, 8, 10, 94⟩,
  ⟨95, 20, 8, 10, 94⟩,
  ⟨95, 64, 8, 8, 60⟩,
  ⟨95, 65, 8, 10, 94⟩,
  ⟨95, 66, 8, 10, 94⟩,
  ⟨95, 68, 8, 10, 94⟩,
  ⟨95, 69, 8, 12, 116⟩,
  ⟨95, 72, 8, 10, 94⟩,
  ⟨95, 73, 8, 12, 116⟩,
  ⟨95, 74, 8, 12, 116⟩,
  ⟨95, 80, 8, 10, 94⟩,
  ⟨95, 82, 8, 12, 116⟩,
  ⟨95, 84, 8, 12, 116⟩,
  ⟨96, 32, 10, 12, 32⟩,
  ⟨96, 64, 10, 12, 32⟩,
  ⟨96, 96, 0, 14, 28⟩]

theorem erdos1011PriceS10A7L5EdgeRange91Keys : erdos1011PriceS10A7L5EdgeRange91Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange91Domain 91 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange91Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange91Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange91 {R J : Nat}
    (hR : 91 ≤ R ∧ R < 97) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange91Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange91Keys erdos1011PriceS10A7L5EdgeRange91Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange91
