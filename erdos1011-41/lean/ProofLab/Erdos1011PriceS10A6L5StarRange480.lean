import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange480Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange480Table : List Erdos1011PriceWitness := [
  ⟨480, 32, 8, 8, 32⟩,
  ⟨480, 64, 8, 8, 32⟩,
  ⟨480, 96, 8, 10, 52⟩,
  ⟨480, 128, 8, 8, 32⟩,
  ⟨480, 160, 8, 10, 52⟩,
  ⟨480, 192, 8, 10, 52⟩,
  ⟨480, 224, 8, 12, 60⟩,
  ⟨480, 256, 8, 8, 32⟩,
  ⟨480, 288, 8, 10, 52⟩,
  ⟨480, 320, 8, 10, 52⟩,
  ⟨480, 352, 8, 12, 60⟩,
  ⟨480, 384, 8, 10, 52⟩,
  ⟨480, 416, 8, 12, 60⟩,
  ⟨480, 448, 8, 12, 60⟩,
  ⟨480, 480, 0, 12, 48⟩,
  ⟨481, 1, 8, 6, 38⟩,
  ⟨481, 32, 8, 8, 40⟩,
  ⟨481, 33, 8, 8, 64⟩,
  ⟨481, 64, 8, 8, 40⟩,
  ⟨481, 65, 8, 8, 64⟩,
  ⟨481, 96, 6, 10, 68⟩,
  ⟨481, 97, 6, 10, 78⟩,
  ⟨481, 128, 8, 8, 40⟩,
  ⟨481, 129, 8, 8, 64⟩,
  ⟨481, 160, 6, 10, 68⟩,
  ⟨481, 161, 6, 10, 78⟩,
  ⟨481, 192, 6, 10, 68⟩,
  ⟨481, 193, 6, 10, 78⟩,
  ⟨481, 224, 6, 10, 78⟩,
  ⟨481, 225, 6, 12, 78⟩,
  ⟨481, 256, 8, 8, 40⟩,
  ⟨481, 257, 8, 8, 64⟩,
  ⟨481, 288, 6, 10, 68⟩,
  ⟨481, 289, 6, 10, 78⟩,
  ⟨481, 320, 6, 10, 68⟩,
  ⟨481, 321, 6, 10, 78⟩,
  ⟨481, 352, 6, 10, 78⟩,
  ⟨481, 353, 6, 12, 78⟩,
  ⟨481, 384, 6, 10, 68⟩,
  ⟨481, 385, 6, 10, 78⟩,
  ⟨481, 416, 6, 10, 78⟩,
  ⟨481, 417, 6, 12, 78⟩,
  ⟨481, 448, 6, 10, 78⟩,
  ⟨481, 449, 6, 12, 78⟩,
  ⟨481, 480, 4, 12, 68⟩,
  ⟨481, 481, 0, 12, 60⟩,
  ⟨482, 2, 8, 6, 38⟩,
  ⟨482, 32, 8, 8, 40⟩,
  ⟨482, 34, 8, 8, 64⟩,
  ⟨482, 64, 8, 8, 40⟩,
  ⟨482, 66, 8, 8, 64⟩,
  ⟨482, 96, 6, 10, 68⟩,
  ⟨482, 98, 6, 10, 78⟩,
  ⟨482, 128, 8, 8, 40⟩,
  ⟨482, 130, 8, 8, 64⟩,
  ⟨482, 160, 6, 10, 68⟩,
  ⟨482, 162, 6, 10, 78⟩,
  ⟨482, 192, 6, 10, 68⟩,
  ⟨482, 194, 6, 10, 78⟩,
  ⟨482, 224, 6, 10, 78⟩,
  ⟨482, 226, 6, 12, 78⟩,
  ⟨482, 256, 8, 8, 40⟩,
  ⟨482, 258, 8, 8, 64⟩,
  ⟨482, 288, 6, 10, 68⟩,
  ⟨482, 290, 6, 10, 78⟩,
  ⟨482, 320, 6, 10, 68⟩,
  ⟨482, 322, 6, 10, 78⟩,
  ⟨482, 352, 6, 10, 78⟩,
  ⟨482, 354, 6, 12, 78⟩,
  ⟨482, 384, 6, 10, 68⟩,
  ⟨482, 386, 6, 10, 78⟩,
  ⟨482, 416, 6, 10, 78⟩,
  ⟨482, 418, 6, 12, 78⟩,
  ⟨482, 448, 6, 10, 78⟩,
  ⟨482, 450, 6, 12, 78⟩,
  ⟨482, 480, 4, 12, 68⟩,
  ⟨482, 482, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange480Keys : erdos1011PriceS10A6L5StarRange480Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange480Domain 480 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange480Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange480Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange480 {R J : Nat}
    (hR : 480 ≤ R ∧ R < 483) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange480Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange480Keys erdos1011PriceS10A6L5StarRange480Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange480
