import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange699Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange699Table : List Erdos1011PriceWitness := [
  ⟨699, 1, 6, 6, 52⟩,
  ⟨699, 2, 6, 4, 52⟩,
  ⟨699, 8, 6, 4, 52⟩,
  ⟨699, 9, 6, 6, 84⟩,
  ⟨699, 10, 6, 6, 84⟩,
  ⟨699, 16, 6, 6, 52⟩,
  ⟨699, 18, 6, 6, 84⟩,
  ⟨699, 32, 6, 6, 52⟩,
  ⟨699, 33, 6, 8, 84⟩,
  ⟨699, 34, 6, 6, 84⟩,
  ⟨699, 40, 6, 6, 84⟩,
  ⟨699, 41, 6, 8, 106⟩,
  ⟨699, 42, 6, 8, 106⟩,
  ⟨699, 48, 6, 8, 84⟩,
  ⟨699, 50, 6, 8, 106⟩,
  ⟨699, 128, 6, 6, 52⟩,
  ⟨699, 129, 6, 8, 84⟩,
  ⟨699, 130, 6, 6, 84⟩,
  ⟨699, 136, 6, 6, 84⟩,
  ⟨699, 137, 6, 8, 106⟩,
  ⟨699, 138, 6, 8, 106⟩,
  ⟨699, 144, 6, 8, 84⟩,
  ⟨699, 146, 6, 8, 106⟩,
  ⟨699, 160, 6, 8, 84⟩,
  ⟨699, 161, 4, 10, 106⟩,
  ⟨699, 162, 6, 8, 106⟩,
  ⟨699, 168, 6, 8, 106⟩,
  ⟨699, 169, 4, 10, 116⟩,
  ⟨699, 170, 5, 10, 120⟩,
  ⟨699, 176, 4, 10, 106⟩,
  ⟨699, 178, 4, 10, 116⟩,
  ⟨699, 512, 6, 6, 52⟩,
  ⟨699, 513, 6, 8, 84⟩,
  ⟨699, 514, 6, 6, 84⟩,
  ⟨699, 520, 6, 6, 84⟩,
  ⟨699, 521, 6, 8, 106⟩,
  ⟨699, 522, 6, 8, 106⟩,
  ⟨699, 528, 6, 8, 84⟩,
  ⟨699, 530, 6, 8, 106⟩,
  ⟨699, 544, 6, 8, 84⟩,
  ⟨699, 545, 4, 10, 106⟩,
  ⟨699, 546, 6, 8, 106⟩,
  ⟨699, 552, 6, 8, 106⟩,
  ⟨699, 553, 4, 10, 116⟩,
  ⟨699, 554, 5, 10, 120⟩,
  ⟨699, 560, 4, 10, 106⟩,
  ⟨699, 562, 4, 10, 116⟩,
  ⟨699, 640, 6, 8, 84⟩,
  ⟨699, 641, 4, 10, 106⟩,
  ⟨699, 642, 6, 8, 106⟩,
  ⟨699, 648, 6, 8, 106⟩,
  ⟨699, 649, 4, 10, 116⟩,
  ⟨699, 650, 5, 10, 120⟩,
  ⟨699, 656, 4, 10, 106⟩,
  ⟨699, 658, 4, 10, 116⟩,
  ⟨699, 672, 4, 10, 104⟩,
  ⟨699, 673, 4, 12, 110⟩,
  ⟨699, 674, 4, 10, 114⟩,
  ⟨699, 680, 4, 10, 114⟩,
  ⟨699, 681, 4, 12, 112⟩,
  ⟨699, 682, 4, 12, 120⟩,
  ⟨699, 688, 4, 12, 110⟩,
  ⟨699, 690, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange699Keys : erdos1011PriceS10A6L5StarRange699Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange699Domain 699 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange699Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange699Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange699 {R J : Nat}
    (hR : 699 ≤ R ∧ R < 700) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange699Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange699Keys erdos1011PriceS10A6L5StarRange699Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange699
