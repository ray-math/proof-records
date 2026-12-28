import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange369Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange369Table : List Erdos1011PriceWitness := [
  ⟨369, 1, 8, 8, 46⟩,
  ⟨369, 16, 8, 8, 46⟩,
  ⟨369, 32, 8, 8, 46⟩,
  ⟨369, 33, 8, 10, 72⟩,
  ⟨369, 48, 8, 10, 72⟩,
  ⟨369, 64, 8, 8, 46⟩,
  ⟨369, 65, 8, 10, 72⟩,
  ⟨369, 80, 8, 10, 72⟩,
  ⟨369, 96, 8, 10, 72⟩,
  ⟨369, 97, 8, 10, 86⟩,
  ⟨369, 112, 8, 10, 86⟩,
  ⟨369, 256, 8, 8, 46⟩,
  ⟨369, 257, 8, 10, 72⟩,
  ⟨369, 272, 8, 10, 72⟩,
  ⟨369, 288, 8, 10, 72⟩,
  ⟨369, 289, 8, 10, 86⟩,
  ⟨369, 304, 8, 10, 86⟩,
  ⟨369, 320, 8, 10, 72⟩,
  ⟨369, 321, 8, 10, 86⟩,
  ⟨369, 336, 8, 10, 86⟩,
  ⟨369, 352, 6, 12, 82⟩,
  ⟨369, 353, 6, 12, 82⟩,
  ⟨369, 368, 6, 12, 82⟩,
  ⟨370, 2, 10, 6, 48⟩,
  ⟨370, 16, 10, 6, 48⟩,
  ⟨370, 18, 8, 8, 76⟩,
  ⟨370, 32, 8, 10, 50⟩,
  ⟨370, 34, 8, 10, 76⟩,
  ⟨370, 48, 8, 10, 76⟩,
  ⟨370, 50, 8, 10, 86⟩,
  ⟨370, 64, 8, 10, 50⟩,
  ⟨370, 66, 8, 10, 76⟩,
  ⟨370, 80, 8, 10, 76⟩,
  ⟨370, 82, 8, 10, 86⟩,
  ⟨370, 96, 8, 10, 76⟩,
  ⟨370, 98, 8, 10, 88⟩,
  ⟨370, 112, 8, 10, 88⟩,
  ⟨370, 114, 8, 12, 84⟩,
  ⟨370, 256, 8, 10, 50⟩,
  ⟨370, 258, 8, 10, 76⟩,
  ⟨370, 272, 8, 10, 76⟩,
  ⟨370, 274, 8, 10, 86⟩,
  ⟨370, 288, 8, 10, 76⟩,
  ⟨370, 290, 8, 10, 88⟩,
  ⟨370, 304, 8, 10, 88⟩,
  ⟨370, 306, 8, 12, 84⟩,
  ⟨370, 320, 8, 10, 76⟩,
  ⟨370, 322, 8, 10, 88⟩,
  ⟨370, 336, 8, 10, 88⟩,
  ⟨370, 338, 8, 12, 84⟩,
  ⟨370, 352, 6, 12, 80⟩,
  ⟨370, 354, 4, 12, 80⟩,
  ⟨370, 368, 4, 12, 80⟩,
  ⟨370, 370, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange369Keys : erdos1011PriceS10A7L5EdgeRange369Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange369Domain 369 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange369Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange369Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange369 {R J : Nat}
    (hR : 369 ≤ R ∧ R < 371) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange369Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange369Keys erdos1011PriceS10A7L5EdgeRange369Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange369
