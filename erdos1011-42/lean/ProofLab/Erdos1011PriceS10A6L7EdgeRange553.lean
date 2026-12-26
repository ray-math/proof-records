import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange553Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange553Table : List Erdos1011PriceWitness := [
  ⟨553, 1, 10, 8, 44⟩,
  ⟨553, 8, 10, 8, 44⟩,
  ⟨553, 9, 10, 8, 64⟩,
  ⟨553, 32, 10, 8, 42⟩,
  ⟨553, 33, 10, 8, 64⟩,
  ⟨553, 40, 10, 8, 64⟩,
  ⟨553, 41, 10, 10, 64⟩,
  ⟨553, 512, 8, 12, 40⟩,
  ⟨553, 513, 8, 12, 58⟩,
  ⟨553, 520, 8, 12, 58⟩,
  ⟨553, 521, 6, 12, 58⟩,
  ⟨553, 544, 8, 10, 60⟩,
  ⟨553, 545, 8, 12, 62⟩,
  ⟨553, 552, 8, 12, 62⟩,
  ⟨553, 553, 0, 12, 48⟩,
  ⟨554, 2, 10, 8, 44⟩,
  ⟨554, 8, 10, 8, 42⟩,
  ⟨554, 10, 10, 8, 64⟩,
  ⟨554, 32, 10, 8, 44⟩,
  ⟨554, 34, 10, 8, 64⟩,
  ⟨554, 40, 10, 8, 64⟩,
  ⟨554, 42, 10, 10, 64⟩,
  ⟨554, 512, 8, 12, 40⟩,
  ⟨554, 514, 8, 12, 58⟩,
  ⟨554, 520, 8, 10, 60⟩,
  ⟨554, 522, 8, 12, 62⟩,
  ⟨554, 544, 8, 12, 58⟩,
  ⟨554, 546, 6, 12, 58⟩,
  ⟨554, 552, 8, 12, 62⟩,
  ⟨554, 554, 0, 12, 48⟩,
  ⟨555, 1, 10, 8, 52⟩,
  ⟨555, 2, 10, 8, 52⟩,
  ⟨555, 8, 10, 6, 50⟩,
  ⟨555, 9, 10, 8, 80⟩,
  ⟨555, 10, 10, 8, 82⟩,
  ⟨555, 32, 10, 6, 50⟩,
  ⟨555, 33, 10, 8, 82⟩,
  ⟨555, 34, 10, 8, 80⟩,
  ⟨555, 40, 10, 8, 78⟩,
  ⟨555, 41, 10, 8, 92⟩,
  ⟨555, 42, 10, 8, 92⟩,
  ⟨555, 512, 8, 10, 48⟩,
  ⟨555, 513, 8, 10, 74⟩,
  ⟨555, 514, 8, 10, 74⟩,
  ⟨555, 520, 8, 10, 74⟩,
  ⟨555, 521, 6, 10, 84⟩,
  ⟨555, 522, 6, 10, 86⟩,
  ⟨555, 544, 8, 10, 74⟩,
  ⟨555, 545, 6, 10, 86⟩,
  ⟨555, 546, 6, 10, 84⟩,
  ⟨555, 552, 8, 10, 84⟩,
  ⟨555, 553, 8, 10, 82⟩,
  ⟨555, 554, 8, 10, 82⟩,
  ⟨556, 4, 10, 10, 42⟩,
  ⟨556, 8, 10, 8, 42⟩,
  ⟨556, 32, 10, 8, 40⟩,
  ⟨556, 36, 10, 10, 62⟩,
  ⟨556, 40, 10, 10, 62⟩,
  ⟨556, 512, 8, 10, 42⟩,
  ⟨556, 516, 8, 12, 58⟩,
  ⟨556, 520, 8, 10, 60⟩,
  ⟨556, 544, 8, 10, 60⟩,
  ⟨556, 548, 8, 12, 62⟩,
  ⟨556, 552, 8, 12, 64⟩]

theorem erdos1011PriceS10A6L7EdgeRange553Keys : erdos1011PriceS10A6L7EdgeRange553Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange553Domain 553 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange553Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange553Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange553 {R J : Nat}
    (hR : 553 ≤ R ∧ R < 557) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange553Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange553Keys erdos1011PriceS10A6L7EdgeRange553Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange553
