import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange154Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange154Table : List Erdos1011PriceWitness := [
  ⟨154, 2, 10, 8, 60⟩,
  ⟨154, 8, 10, 10, 60⟩,
  ⟨154, 10, 10, 10, 82⟩,
  ⟨154, 16, 10, 10, 60⟩,
  ⟨154, 18, 10, 10, 82⟩,
  ⟨154, 128, 10, 12, 48⟩,
  ⟨154, 130, 10, 12, 70⟩,
  ⟨154, 136, 10, 12, 70⟩,
  ⟨154, 138, 10, 12, 74⟩,
  ⟨154, 144, 10, 12, 70⟩,
  ⟨154, 146, 10, 12, 74⟩,
  ⟨155, 1, 10, 10, 56⟩,
  ⟨155, 2, 10, 8, 56⟩,
  ⟨155, 8, 10, 8, 56⟩,
  ⟨155, 9, 10, 10, 88⟩,
  ⟨155, 10, 10, 10, 88⟩,
  ⟨155, 16, 10, 10, 56⟩,
  ⟨155, 18, 10, 10, 88⟩,
  ⟨155, 128, 10, 10, 56⟩,
  ⟨155, 129, 10, 12, 88⟩,
  ⟨155, 130, 10, 10, 88⟩,
  ⟨155, 136, 10, 10, 88⟩,
  ⟨155, 137, 10, 12, 102⟩,
  ⟨155, 138, 10, 12, 102⟩,
  ⟨155, 144, 10, 12, 88⟩,
  ⟨155, 146, 10, 12, 102⟩,
  ⟨156, 4, 10, 10, 52⟩,
  ⟨156, 8, 10, 12, 50⟩,
  ⟨156, 16, 10, 10, 52⟩,
  ⟨156, 20, 10, 12, 72⟩,
  ⟨156, 128, 10, 12, 50⟩,
  ⟨156, 132, 10, 12, 72⟩,
  ⟨156, 136, 10, 12, 72⟩,
  ⟨156, 144, 10, 12, 72⟩,
  ⟨156, 148, 10, 12, 76⟩,
  ⟨157, 1, 10, 8, 56⟩,
  ⟨157, 4, 10, 8, 56⟩,
  ⟨157, 5, 10, 10, 88⟩,
  ⟨157, 8, 10, 10, 56⟩,
  ⟨157, 9, 10, 10, 88⟩,
  ⟨157, 16, 10, 10, 56⟩,
  ⟨157, 20, 10, 10, 88⟩,
  ⟨157, 128, 10, 10, 56⟩,
  ⟨157, 129, 10, 10, 88⟩,
  ⟨157, 132, 10, 10, 88⟩,
  ⟨157, 133, 10, 12, 102⟩,
  ⟨157, 136, 10, 12, 88⟩,
  ⟨157, 137, 10, 12, 102⟩,
  ⟨157, 144, 10, 12, 88⟩,
  ⟨157, 148, 10, 12, 102⟩,
  ⟨158, 2, 10, 8, 56⟩,
  ⟨158, 4, 10, 10, 56⟩,
  ⟨158, 8, 10, 10, 56⟩,
  ⟨158, 10, 10, 10, 88⟩,
  ⟨158, 16, 10, 8, 56⟩,
  ⟨158, 18, 10, 10, 88⟩,
  ⟨158, 20, 10, 10, 88⟩,
  ⟨158, 128, 10, 10, 56⟩,
  ⟨158, 130, 10, 10, 88⟩,
  ⟨158, 132, 10, 12, 88⟩,
  ⟨158, 136, 10, 12, 88⟩,
  ⟨158, 138, 10, 12, 102⟩,
  ⟨158, 144, 10, 10, 88⟩,
  ⟨158, 146, 10, 12, 102⟩,
  ⟨158, 148, 10, 12, 102⟩]

theorem erdos1011PriceS10A7L5EdgeRange154Keys : erdos1011PriceS10A7L5EdgeRange154Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange154Domain 154 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange154Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange154Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange154 {R J : Nat}
    (hR : 154 ≤ R ∧ R < 159) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange154Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange154Keys erdos1011PriceS10A7L5EdgeRange154Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange154
