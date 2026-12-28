import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange369Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange369Table : List Erdos1011PriceWitness := [
  ⟨369, 1, 8, 8, 46⟩,
  ⟨369, 16, 8, 8, 46⟩,
  ⟨369, 17, 8, 8, 72⟩,
  ⟨369, 32, 8, 8, 46⟩,
  ⟨369, 33, 8, 10, 72⟩,
  ⟨369, 64, 8, 8, 46⟩,
  ⟨369, 80, 8, 10, 72⟩,
  ⟨369, 256, 8, 8, 46⟩,
  ⟨369, 257, 8, 10, 72⟩,
  ⟨369, 272, 8, 10, 72⟩,
  ⟨369, 273, 8, 10, 84⟩,
  ⟨369, 288, 8, 10, 72⟩,
  ⟨369, 289, 8, 10, 86⟩,
  ⟨369, 320, 8, 10, 72⟩,
  ⟨369, 336, 8, 10, 86⟩,
  ⟨370, 2, 10, 6, 48⟩,
  ⟨370, 16, 8, 8, 50⟩,
  ⟨370, 18, 8, 8, 74⟩,
  ⟨370, 32, 8, 10, 48⟩,
  ⟨370, 34, 8, 10, 74⟩,
  ⟨370, 64, 10, 8, 48⟩,
  ⟨370, 66, 8, 8, 76⟩,
  ⟨370, 80, 8, 8, 76⟩,
  ⟨370, 82, 8, 10, 86⟩,
  ⟨370, 256, 8, 10, 48⟩,
  ⟨370, 258, 8, 10, 74⟩,
  ⟨370, 272, 8, 10, 74⟩,
  ⟨370, 274, 8, 10, 84⟩,
  ⟨370, 288, 8, 10, 74⟩,
  ⟨370, 290, 8, 10, 86⟩,
  ⟨370, 320, 8, 10, 74⟩,
  ⟨370, 322, 8, 10, 86⟩,
  ⟨370, 336, 8, 10, 86⟩,
  ⟨370, 338, 8, 10, 84⟩,
  ⟨371, 1, 8, 8, 48⟩,
  ⟨371, 2, 8, 6, 48⟩,
  ⟨371, 16, 8, 6, 48⟩,
  ⟨371, 17, 6, 8, 80⟩,
  ⟨371, 18, 6, 8, 80⟩,
  ⟨371, 32, 8, 8, 48⟩,
  ⟨371, 33, 6, 8, 80⟩,
  ⟨371, 34, 6, 8, 80⟩,
  ⟨371, 64, 8, 8, 48⟩,
  ⟨371, 66, 6, 8, 80⟩,
  ⟨371, 80, 6, 8, 80⟩,
  ⟨371, 82, 6, 8, 96⟩,
  ⟨371, 256, 8, 8, 48⟩,
  ⟨371, 257, 6, 8, 80⟩,
  ⟨371, 258, 6, 8, 80⟩,
  ⟨371, 272, 6, 8, 80⟩,
  ⟨371, 273, 6, 10, 96⟩,
  ⟨371, 274, 6, 8, 96⟩,
  ⟨371, 288, 6, 8, 80⟩,
  ⟨371, 289, 6, 10, 96⟩,
  ⟨371, 290, 6, 10, 96⟩,
  ⟨371, 320, 6, 8, 80⟩,
  ⟨371, 322, 6, 10, 96⟩,
  ⟨371, 336, 6, 10, 96⟩,
  ⟨371, 338, 6, 10, 102⟩,
  ⟨372, 4, 10, 6, 48⟩,
  ⟨372, 16, 10, 8, 48⟩,
  ⟨372, 20, 8, 8, 76⟩,
  ⟨372, 32, 8, 10, 48⟩,
  ⟨372, 36, 8, 10, 74⟩,
  ⟨372, 64, 8, 8, 50⟩,
  ⟨372, 68, 8, 8, 74⟩,
  ⟨372, 80, 8, 8, 76⟩,
  ⟨372, 84, 8, 10, 86⟩,
  ⟨372, 256, 8, 10, 48⟩,
  ⟨372, 260, 8, 10, 74⟩,
  ⟨372, 272, 8, 10, 74⟩,
  ⟨372, 276, 8, 10, 86⟩,
  ⟨372, 288, 8, 10, 74⟩,
  ⟨372, 292, 8, 10, 86⟩,
  ⟨372, 320, 8, 10, 74⟩,
  ⟨372, 324, 8, 10, 84⟩,
  ⟨372, 336, 8, 10, 86⟩,
  ⟨372, 340, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange369Keys : erdos1011PriceS10A6L7EdgeRange369Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange369Domain 369 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange369Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange369Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange369 {R J : Nat}
    (hR : 369 ≤ R ∧ R < 373) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange369Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange369Keys erdos1011PriceS10A6L7EdgeRange369Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange369
