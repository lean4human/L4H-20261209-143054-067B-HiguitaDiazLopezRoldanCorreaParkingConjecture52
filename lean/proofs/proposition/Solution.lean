-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConjecture52

private theorem parking52_after_eq {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) (v : V) :
    parking52After V G s v = Parking.after G s v := by
  rfl

private theorem parking52_seq_eq {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : Nat) (s : Finset V) :
    parking52Seq V G k s = Parking.seq G k s := by
  induction k generalizing s with
  | zero => simp only [parking52Seq, Parking.seq]
  | succ k ih => simp only [parking52Seq, Parking.seq, parking52_after_eq, ih]

private theorem parking52_static_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) :
    parking52Static V G k = Parking.static G k := by
  unfold parking52Static Parking.static
  refine congrArg (fun jammedSets : Finset (Finset V) =>
    ((jammedSets.filter (fun s => s.card ≤ k)).card : ℚ) / (jammedSets.card : ℚ)) ?_
  apply Finset.ext
  intro s
  simp only [Finset.mem_filter, parking52Jammed, Parking.jammed]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply Parking.not_conjecture52
  unfold Parking.Conjecture52
  intro V _ _ G _ hdegree k
  unfold wishpool_target_prop at h
  simpa only [parking52_seq_eq, parking52_static_eq] using h V G hdegree k
