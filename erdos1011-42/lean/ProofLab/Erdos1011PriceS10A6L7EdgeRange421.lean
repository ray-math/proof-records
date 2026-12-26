import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange421Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange421Table : List Erdos1011PriceWitness := [
  ⟨421, 1, 8, 6, 46⟩,
  ⟨421, 4, 8, 6, 48⟩,
  ⟨421, 5, 8, 6, 72⟩,
  ⟨421, 32, 8, 6, 48⟩,
  ⟨421, 33, 8, 6, 72⟩,
  ⟨421, 36, 8, 6, 72⟩,
  ⟨421, 37, 8, 8, 80⟩,
  ⟨421, 128, 8, 10, 46⟩,
  ⟨421, 129, 8, 8, 72⟩,
  ⟨421, 132, 8, 10, 72⟩,
  ⟨421, 133, 8, 10, 82⟩,
  ⟨421, 160, 8, 10, 72⟩,
  ⟨421, 161, 8, 10, 82⟩,
  ⟨421, 164, 8, 10, 82⟩,
  ⟨421, 165, 8, 10, 76⟩,
  ⟨421, 256, 8, 10, 46⟩,
  ⟨421, 257, 8, 8, 72⟩,
  ⟨421, 260, 8, 10, 72⟩,
  ⟨421, 261, 8, 10, 82⟩,
  ⟨421, 288, 8, 10, 72⟩,
  ⟨421, 289, 8, 10, 82⟩,
  ⟨421, 292, 8, 10, 82⟩,
  ⟨421, 293, 8, 10, 76⟩,
  ⟨421, 384, 6, 10, 64⟩,
  ⟨421, 385, 6, 10, 74⟩,
  ⟨421, 388, 4, 10, 74⟩,
  ⟨421, 389, 4, 10, 74⟩,
  ⟨421, 416, 4, 10, 74⟩,
  ⟨421, 417, 4, 10, 74⟩,
  ⟨421, 420, 4, 10, 68⟩,
  ⟨421, 421, 0, 12, 60⟩,
  ⟨422, 2, 8, 8, 40⟩,
  ⟨422, 4, 8, 8, 40⟩,
  ⟨422, 32, 8, 6, 40⟩,
  ⟨422, 34, 8, 8, 64⟩,
  ⟨422, 36, 8, 8, 64⟩,
  ⟨422, 128, 8, 8, 40⟩,
  ⟨422, 130, 8, 8, 68⟩,
  ⟨422, 132, 8, 8, 68⟩,
  ⟨422, 160, 8, 8, 66⟩,
  ⟨422, 162, 6, 10, 78⟩,
  ⟨422, 164, 6, 10, 78⟩,
  ⟨422, 256, 8, 8, 40⟩,
  ⟨422, 258, 8, 8, 68⟩,
  ⟨422, 260, 8, 8, 68⟩,
  ⟨422, 288, 8, 8, 66⟩,
  ⟨422, 290, 6, 10, 78⟩,
  ⟨422, 292, 6, 10, 78⟩,
  ⟨422, 384, 6, 10, 66⟩,
  ⟨422, 386, 6, 10, 76⟩,
  ⟨422, 388, 6, 10, 76⟩,
  ⟨422, 416, 6, 10, 76⟩,
  ⟨422, 418, 6, 10, 76⟩,
  ⟨422, 420, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange421Keys : erdos1011PriceS10A6L7EdgeRange421Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange421Domain 421 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange421Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange421Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange421 {R J : Nat}
    (hR : 421 ≤ R ∧ R < 423) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange421Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange421Keys erdos1011PriceS10A6L7EdgeRange421Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange421
