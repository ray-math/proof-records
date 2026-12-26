import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange511J2Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (458 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange511J2Table : List Erdos1011PriceWitness := [
  ⟨511, 458, 2, 10, 114⟩,
  ⟨511, 464, 3, 8, 102⟩,
  ⟨511, 466, 2, 10, 114⟩,
  ⟨511, 468, 2, 10, 114⟩,
  ⟨511, 480, 2, 10, 100⟩,
  ⟨511, 481, 2, 10, 106⟩,
  ⟨511, 482, 2, 10, 106⟩,
  ⟨511, 484, 2, 10, 106⟩,
  ⟨511, 485, 0, 12, 110⟩,
  ⟨511, 488, 2, 10, 106⟩,
  ⟨511, 489, 0, 12, 110⟩,
  ⟨511, 490, 0, 12, 110⟩,
  ⟨511, 496, 2, 10, 106⟩,
  ⟨511, 498, 0, 12, 110⟩,
  ⟨511, 500, 0, 12, 110⟩]

theorem erdos1011PriceS10A6L5StarRange511J2Keys : erdos1011PriceS10A6L5StarRange511J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange511J2Domain 511 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange511J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange511J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange511J2 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 458 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange511J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange511J2Keys erdos1011PriceS10A6L5StarRange511J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange511J2
