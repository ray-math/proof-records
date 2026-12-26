import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange511J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (458 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange511J2Table : List Erdos1011PriceWitness := [
  ⟨511, 458, 2, 10, 116⟩,
  ⟨511, 464, 3, 8, 102⟩,
  ⟨511, 466, 2, 10, 116⟩,
  ⟨511, 468, 2, 10, 116⟩,
  ⟨511, 480, 2, 10, 100⟩,
  ⟨511, 481, 2, 10, 110⟩,
  ⟨511, 482, 2, 10, 110⟩,
  ⟨511, 484, 2, 10, 110⟩,
  ⟨511, 485, 1, 12, 118⟩,
  ⟨511, 488, 2, 10, 110⟩,
  ⟨511, 489, 1, 12, 118⟩,
  ⟨511, 490, 1, 12, 118⟩,
  ⟨511, 496, 2, 10, 110⟩,
  ⟨511, 498, 1, 12, 118⟩,
  ⟨511, 500, 1, 12, 118⟩]

theorem erdos1011PriceS10A7L5EdgeRange511J2Keys : erdos1011PriceS10A7L5EdgeRange511J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange511J2Domain 511 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange511J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange511J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange511J2 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 458 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange511J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange511J2Keys erdos1011PriceS10A7L5EdgeRange511J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange511J2
