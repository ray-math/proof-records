import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange0Table : List Erdos1011PriceWitness := [
  ⟨1, 1, 0, 14, 14⟩,
  ⟨2, 2, 0, 14, 14⟩,
  ⟨3, 1, 10, 14, 54⟩,
  ⟨3, 2, 10, 14, 54⟩,
  ⟨4, 4, 0, 14, 14⟩,
  ⟨5, 1, 10, 12, 40⟩,
  ⟨5, 4, 10, 12, 40⟩,
  ⟨5, 5, 0, 14, 28⟩,
  ⟨6, 2, 10, 14, 54⟩,
  ⟨6, 4, 10, 14, 54⟩,
  ⟨7, 1, 10, 12, 80⟩,
  ⟨7, 2, 10, 14, 66⟩,
  ⟨7, 4, 10, 12, 80⟩,
  ⟨7, 5, 10, 14, 78⟩,
  ⟨8, 8, 0, 14, 14⟩,
  ⟨9, 1, 10, 12, 40⟩,
  ⟨9, 8, 10, 12, 40⟩,
  ⟨9, 9, 0, 14, 28⟩,
  ⟨10, 2, 10, 12, 40⟩,
  ⟨10, 8, 10, 12, 40⟩,
  ⟨10, 10, 0, 14, 28⟩,
  ⟨11, 1, 10, 12, 52⟩,
  ⟨11, 2, 10, 12, 52⟩,
  ⟨11, 8, 10, 10, 64⟩,
  ⟨11, 9, 10, 12, 64⟩,
  ⟨11, 10, 10, 12, 64⟩,
  ⟨12, 4, 10, 14, 54⟩,
  ⟨12, 8, 10, 14, 54⟩,
  ⟨13, 1, 10, 10, 64⟩,
  ⟨13, 4, 10, 12, 52⟩,
  ⟨13, 5, 10, 12, 64⟩,
  ⟨13, 8, 10, 12, 52⟩,
  ⟨13, 9, 10, 12, 64⟩,
  ⟨14, 2, 10, 12, 80⟩,
  ⟨14, 4, 10, 14, 66⟩,
  ⟨14, 8, 10, 12, 80⟩,
  ⟨14, 10, 10, 14, 78⟩,
  ⟨15, 1, 10, 10, 76⟩,
  ⟨15, 2, 10, 12, 64⟩,
  ⟨15, 4, 10, 12, 64⟩,
  ⟨15, 5, 10, 12, 86⟩,
  ⟨15, 8, 10, 10, 76⟩,
  ⟨15, 9, 10, 12, 98⟩,
  ⟨15, 10, 10, 12, 86⟩]

theorem erdos1011PriceS10A7L5EdgeRange0Keys : erdos1011PriceS10A7L5EdgeRange0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange0Domain 0 16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 16) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange0Keys erdos1011PriceS10A7L5EdgeRange0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange0
